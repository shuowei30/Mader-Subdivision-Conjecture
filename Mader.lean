import Mathlib.Logic.Function.Defs
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset

noncomputable section

open Finset
open scoped BigOperators

namespace Mader

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

/-! ## 1. Introduction -/

section

variable {V : Type}

def Follows (D : V → V → Prop) (x y : V) : List V → Prop
  | [] => D x y
  | z :: zs => D x z ∧ Follows D z y zs

def HasTT (D : V → V → Prop) (k : Nat) : Prop :=
  ∃ (b : Fin k → V) (L : Fin k × Fin k → List V),
    Function.Injective b ∧
    (∀ i j, i < j → Follows D (b i) (b j) (L (i,j)) ∧
      (b i :: (L (i,j) ++ [b j])).Nodup ∧ ∀ t, b t ∉ L (i,j)) ∧
    ∀ i j p q, i < j → p < q → (i,j) ≠ (p,q) →
      ∀ w, w ∈ L (i,j) → w ∉ L (p,q)

def MinOut (D : V → V → Prop) (d : Nat) : Prop :=
  ∀ x, ∃ f : Fin d → V, Function.Injective f ∧ ∀ i, D x (f i)

end

/-! ## 2. Choosing internally disjoint paths -/

section

variable {V : Type} [Fintype V] [DecidableEq V]

def energy (u : V → ℝ) := ∑ w, (u w)^2

lemma energy_nn (u : V → ℝ) : 0 ≤ energy u :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma dsum {I : Type} (t : Finset I) (f : I → ℝ) (b : ℝ) :
    (∑ i ∈ t, f i) / b = ∑ i ∈ t, f i / b := by simp only [div_eq_mul_inv, sum_mul]

def Offers (P : Finset V → Prop) (u : V → ℝ) : Prop :=
  ∀ (f : V → ℝ), (∀ w, 0 ≤ f w) → ∀ r : ℝ, (∑ w, u w * f w) < r →
    ∃ A, P A ∧ (∑ w ∈ A, f w) < r

lemma of_family {I : Type} (s : Finset I) (hs : s.Nonempty)
    (A : I → Finset V) {P : Finset V → Prop} (h : ∀ i ∈ s, P (A i)) :
    Offers P (fun w => (∑ i ∈ s, if w ∈ A i then (1:ℝ) else 0) / s.card) := by
  intro f hf r hr
  have hp : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  simp_rw [div_mul_eq_mul_div, ← dsum, Finset.sum_mul, ite_mul, one_mul, zero_mul] at hr
  rw [sum_comm] at hr
  obtain ⟨i,hi,hi'⟩ := exists_lt_of_sum_lt (show
      (∑ i ∈ s, ∑ w, if w ∈ A i then f w else 0) < ∑ _i ∈ s, r from by
    simpa [mul_comm] using (div_lt_iff₀ hp).mp hr)
  exact ⟨A i, h i hi, by simpa [← sum_filter] using hi'⟩

lemma l2sum {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (a : ι → κ → ℝ) (r : ι → ℝ)
    (hr : ∀ i ∈ s, 0 ≤ r i)
    (ha : ∀ i ∈ s, ∑ j ∈ t, (a i j)^2 ≤ (r i)^2) :
    (∑ j ∈ t, (∑ i ∈ s, a i j)^2) ≤ (∑ i ∈ s, r i)^2 := by
  have h (i) (hi : i ∈ s) (l) (hl : l ∈ s) :
      ∑ j ∈ t, a i j * a l j ≤ r i * r l := by
    have aux := (sum_mul_sq_le_sq_mul_sq t (a i) (a l)).trans
      (mul_le_mul (ha i hi) (ha l hl) (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
    rw [← mul_pow] at aux
    nlinarith [mul_nonneg (hr i hi) (hr l hl)]
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  rw [sum_comm]
  exact sum_le_sum fun l hl => h l hl i hi

def restrictLoad (u : V → ℝ) (B : Finset V) (p : ℝ) (w : V) :=
  if w ∈ B then 0 else u w / (1-p)

lemma restrict_nn {u : V → ℝ} (hu : ∀ w, 0 ≤ u w) (B : Finset V) {p : ℝ}
    (hp : p < 1) (w : V) : 0 ≤ restrictLoad u B p w := by
  unfold restrictLoad
  split
  · exact le_rfl
  · exact div_nonneg (hu w) (by linarith)

lemma avoid {u : V → ℝ} (hu : ∀ w, 0 ≤ u w) {P : Finset V → Prop}
    (hP : Offers P u) (B : Finset V) {p : ℝ} (h : ∑ w ∈ B, u w = p) (hp : p < 1) :
    Offers (fun A => P A ∧ Disjoint A B) (restrictLoad u B p) := by
  intro f hf r hr
  have hp' := sub_pos.mpr hp
  have rr : 0 < r := lt_of_le_of_lt (sum_nonneg fun w _ =>
    mul_nonneg (restrict_nn hu B hp w) (hf w)) hr
  let F (w : V) := if w ∈ B then r else f w
  have hF (w) : 0 ≤ F w := by unfold F; split <;> first | exact rr.le | exact hf _
  have he : ∑ w, u w * F w = p*r + (∑ w, restrictLoad u B p w * f w) * (1-p) := by
    have e : p*r = ∑ w, if w ∈ B then u w * r else 0 := by
      rw [← h, sum_mul]
      simp [← sum_filter]
    rw [e, sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro w _
    by_cases hw : w ∈ B
    · simp [F, restrictLoad, hw]
    · simp only [F, restrictLoad, hw, if_false, zero_add]
      field_simp
  have hh : ∑ w, u w * F w < r := by
    rw [he]
    nlinarith [mul_lt_mul_of_pos_right hr hp']
  obtain ⟨A,hA,hlt⟩ := hP F hF _ hh
  have hd : Disjoint A B := by
    refine disjoint_left.mpr fun w hw hb => ?_
    have := (single_le_sum (s := A) (f := F) (fun w _ => hF w) hw).trans_lt hlt
    simp [F, hb] at this
  refine ⟨A, ⟨hA,hd⟩, ?_⟩
  exact lt_of_eq_of_lt (sum_congr rfl fun w hw =>
    (if_neg (disjoint_left.mp hd hw) : F w = f w).symm) hlt

lemma energy_restrict (u : V → ℝ) (B : Finset V) (p : ℝ) :
    energy (restrictLoad u B p) =
      (energy u - ∑ w ∈ B, u w ^ 2) / (1-p)^2 := by
  unfold energy
  have he : (∑ w ∈ B, u w ^ 2) = ∑ w, if w ∈ B then (u w)^2 else 0 := by
    simp [← sum_filter]
  rw [he, ← sum_sub_distrib, dsum]
  apply sum_congr rfl
  intro w _
  by_cases hw : w ∈ B <;> simp [restrictLoad,hw,div_pow]

end

section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {I : Type} [DecidableEq I]

lemma fee_step {a c s p : ℝ} (ha : 0 ≤ a) (hac : a ≤ c)
    (hs : 0 < s) (hcs : c+s = 1/2) (hp : 0 ≤ p) (hp2 : p^2 ≤ c*s) :
    p < 1 ∧ a/(1-p)^2 ≤ a + a^2 + (1 + 2*c/s)*p^2 := by
  have hc := ha.trans hac
  have hp1 : p < 1 := by nlinarith [sq_nonneg (c-s)]
  have hd : 3*s ≤ 2*(1-p)^2 := by
    nlinarith [sq_nonneg (2*p-1/2), show c*s ≤ c/2 by nlinarith]
  have haux : a*(3-2*p)*s ≤ 2*c*(1-p)^2 := by
    calc
      _ ≤ 3*c*s := by apply mul_le_mul_of_nonneg_right _ hs.le; nlinarith [mul_nonneg ha hp]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hd hc]
  have pp := sub_pos.mpr hp1
  have hx : a * (3-2*p)/(1-p)^2 ≤ 2*c/s :=
    (div_le_div_iff₀ (by positivity : 0 < (1-p)^2) hs).mpr haux
  have he : a/(1-p)^2 = a + 2*a*p + a*(3-2*p)/(1-p)^2*p^2 := by
    have : 0 < 1-p := by linarith
    field_simp
    ring
  refine ⟨hp1, ?_⟩
  rw [he]
  nlinarith [sq_nonneg (a-p), mul_le_mul_of_nonneg_right hx (sq_nonneg p)]

lemma chooseAvoid (J : Finset I) (u : I → V → ℝ)
    {v : V → ℝ} {P : Finset V → Prop} (hv : Offers P v)
    {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hv' : energy v ≤ c) (hJ : (∑ i ∈ J, energy (u i)) < s) :
    ∃ A, P A ∧ ∑ i ∈ J, (∑ w ∈ A, u i w)^2 < c*s := by
  let f := fun w => Real.sqrt (∑ i ∈ J, u i w ^ 2)
  have e (w) : f w ^ 2 = ∑ i ∈ J, u i w ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have hh : (∑ w, f w ^ 2) < s := by
    simp_rw [e]
    rw [sum_comm]
    exact hJ
  have aux := (sum_mul_sq_le_sq_mul_sq univ v f).trans_lt
    (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hv' hh
      (sum_nonneg fun _ _ => sq_nonneg _) hc)
  have h : (∑ w, v w * f w) < Real.sqrt (c*s) := by
    nlinarith [Real.sqrt_nonneg (c*s), Real.sq_sqrt (mul_pos hc hs).le]
  obtain ⟨A,hA,ht⟩ := hv f (fun _ => Real.sqrt_nonneg _) _ h
  refine ⟨A,hA, (l2sum A J (fun w i => u i w) f
    (fun _ _ => Real.sqrt_nonneg _) (fun w _ => (e w).ge)).trans_lt ?_⟩
  have hn : 0 ≤ ∑ w ∈ A, f w := sum_nonneg fun _ _ => Real.sqrt_nonneg _
  nlinarith [Real.sq_sqrt (mul_pos hc hs).le]

theorem packing (J : Finset I) (P : I → Finset V → Prop) (u : I → V → ℝ)
    (hn : ∀ i ∈ J, ∀ w, 0 ≤ u i w) (ho : ∀ i ∈ J, Offers (P i) (u i))
    (hc : (∑ i ∈ J, energy (u i)) < 1/2) :
    ∃ A : I → Finset V, (∀ i ∈ J, P i (A i)) ∧
      ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (A i) (A j) := by
  induction J using Finset.strongInductionOn generalizing P u with
  | _ J ih =>
    by_cases hne : J.Nonempty
    · obtain ⟨b,hb,hmax⟩ := J.exists_max_image (fun i => energy (u i)) hne
      let K := J.erase b
      have sub : K ⊆ J := erase_subset _ _
      let T := ∑ i ∈ K, energy (u i)
      have hT : 0 ≤ T := sum_nonneg fun _ _ => energy_nn _
      have hcb : T + energy (u b) < 1/2 := by
        unfold T K
        rwa [sum_erase_add _ _ hb]
      let c := (energy (u b) + (1/2-T))/2
      let s := 1/2-c
      have he : energy (u b) < c := by unfold c; linarith
      have hs : T < s := by unfold s c; linarith
      have cs : c+s=1/2 := by unfold s; ring
      have cp := (energy_nn _).trans_lt he
      have sp := hT.trans_lt hs
      have hm : ∀ i ∈ K, energy (u i) ≤ c := fun i hi => (hmax i (sub hi)).trans he.le
      obtain ⟨B,hB,hp⟩ := chooseAvoid K u (ho b hb) cp sp he.le hs
      let p (i : I) := ∑ w ∈ B, u i w
      let d (i : I) := restrictLoad (u i) B (p i)
      let Q (i : I) (A : Finset V) := P i A ∧ Disjoint A B
      have step (i) (hi : i ∈ K) : p i < 1 ∧
          energy (d i) ≤ energy (u i) + energy (u i)^2 + (1+2*c/s)*(p i)^2 := by
        have p2 : p i ^ 2 ≤ c*s :=
          (single_le_sum (s := K) (f := fun j => p j ^ 2)
            (fun _ _ => sq_nonneg _) hi).trans hp.le
        obtain ⟨pl,fee⟩ := fee_step (energy_nn _) (hm i hi) sp cs
          (sum_nonneg fun w _ => hn i (sub hi) w) p2
        refine ⟨pl, le_trans ?_ fee⟩
        unfold d
        rw [energy_restrict]
        exact div_le_div_of_nonneg_right (sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _))
          (sq_nonneg _)
      have bound : (∑ i ∈ K, energy (d i)) < 1/2 := by
        have f1 : ∑ i ∈ K, energy (u i)^2 ≤ c*s := calc
          _ ≤ ∑ i ∈ K, c*energy (u i) := sum_le_sum fun i hi => by
            rw [sq]; exact mul_le_mul_of_nonneg_right (hm _ hi) (energy_nn _)
          _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hs.le cp.le
        have f2 : (1+2*c/s)* (∑ i ∈ K, (p i)^2) ≤ (1+2*c/s)*(c*s) :=
          mul_le_mul_of_nonneg_left hp.le (by positivity)
        have eq : c*s + (1+2*c/s)*(c*s) = c := by
          field_simp
          linear_combination 2*c*s*cs
        refine (sum_le_sum (s := K) fun i hi => (step i hi).2).trans_lt ?_
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
        change T + _ + _ < _
        refine (add_le_add (add_le_add (le_refl T) f1) f2).trans_lt ?_
        rw [add_assoc, eq]
        exact lt_sub_iff_add_lt.mp hs
      obtain ⟨A,hA,hd⟩ := ih K (erase_ssubset hb) Q d
        (fun i hi => restrict_nn (hn i (sub hi)) B (step i hi).1)
        (fun i hi => avoid (hn i (sub hi)) (ho i (sub hi)) B rfl (step i hi).1) bound
      refine ⟨fun i => if i = b then B else A i, ?_, ?_⟩
      · intro i hi
        by_cases e : i = b
        · subst i; simpa using hB
        · simpa only [if_neg e] using (hA i (mem_erase.mpr ⟨e,hi⟩)).1
      · intro i hi j hj ne
        by_cases ei : i = b
        · subst i
          simpa [ne.symm] using (hA j (mem_erase.mpr ⟨ne.symm,hj⟩)).2.symm
        by_cases ej : j = b
        · subst j
          simpa [ei] using (hA i (mem_erase.mpr ⟨ei,hi⟩)).2
        simpa [ei,ej] using hd i (mem_erase.mpr ⟨ei,hi⟩) j (mem_erase.mpr ⟨ej,hj⟩) ne
    · rw [not_nonempty_iff_eq_empty.mp hne]
      exact ⟨fun _ => ∅, by simp⟩

end

section

variable {V : Type} [Fintype V] [DecidableEq V]

variable {D : V → V → Prop} {x y : V}

def via (D : V → V → Prop) (x y : V) (A : Finset V) :=
  ∃ L : List V, Follows D x y L ∧ ∀ w ∈ L, w ∈ A

def Link (D : V → V → Prop) (x y : V) (c : ℝ) :=
  ∃ u : V → ℝ, (∀ w, 0 ≤ u w) ∧ u x = 0 ∧ u y = 0 ∧
    Offers (via D x y) u ∧ energy u ≤ c

lemma restart {z : V} {a b : List V} (h : Follows D x y (a ++ z :: b)) :
    Follows D z y b := by
  induction a generalizing x with
  | nil => exact h.2
  | cons _ _ ih => exact ih h.2

lemma eraseWalk {l : List V} (h : Follows D x y l) :
    ∃ t, Follows D x y t ∧ t.Nodup ∧ ∀ w ∈ t, w ∈ l := by
  induction l generalizing x with
  | nil => exact ⟨[], h, by simp, fun _ hw => hw⟩
  | cons z zs ih =>
    change D x z ∧ Follows D z y zs at h
    obtain ⟨t,ht,hn,hs⟩ := ih h.2
    by_cases hz : z ∈ t
    · obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hz
      refine ⟨z :: b, ⟨h.1,restart ht⟩, (List.nodup_append.mp hn).2.1, ?_⟩
      exact fun w hw => List.mem_cons.mpr (.inr (hs w (List.mem_append.mpr (.inr hw))))
    · refine ⟨z :: t, ⟨h.1,ht⟩, List.nodup_cons.mpr ⟨hz,hn⟩, ?_⟩
      exact fun w hw => List.mem_cons.mpr ((List.mem_cons.mp hw).imp_right (hs w))

lemma via.eraseStart {A : Finset V} (h : via D x y A) : via D x y (A.erase x) := by
  obtain ⟨l,hl,hs⟩ := h
  obtain ⟨t,ht,hn,hs'⟩ := eraseWalk hl
  by_cases hx : x ∈ t
  · obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hx
    refine ⟨b,restart ht, fun w hw => mem_erase.mpr ⟨?_,hs _ (hs' w (by simp [hw]))⟩⟩
    rintro rfl
    exact (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1 hw
  · refine ⟨t,ht, fun w hw => mem_erase.mpr ⟨?_,hs _ (hs' w hw)⟩⟩
    rintro rfl
    exact hx hw

lemma via.simple {A : Finset V} (h : via D x y A) (hne : x ≠ y)
    (hx : x ∉ A) (hy : y ∉ A) :
    ∃ t, Follows D x y t ∧ (x :: (t ++ [y])).Nodup ∧ ∀ w ∈ t, w ∈ A := by
  obtain ⟨l,hl,hs⟩ := h
  obtain ⟨t,ht,hn,hs'⟩ := eraseWalk hl
  have sub : ∀ w ∈ t, w ∈ A := fun w hw => hs _ (hs' w hw)
  refine ⟨t,ht,List.nodup_cons.mpr ⟨?_,?_⟩,sub⟩
  · simp [show x ∉ t from fun hw => hx (sub _ hw), hne]
  · refine List.nodup_append.mpr ⟨hn,by simp,?_⟩
    intro a ha hb
    simp only [List.mem_singleton] at hb
    exact hy (hb ▸ sub a ha)

def pairs (J : Finset ℕ) : Finset (ℕ × ℕ) :=
  (J ×ˢ J).filter fun p => p.1 < p.2

@[simp] lemma pairs_mem {J : Finset ℕ} {p : ℕ × ℕ} :
    p ∈ pairs J ↔ (p.1 ∈ J ∧ p.2 ∈ J) ∧ p.1 < p.2 := by simp [pairs]

def Valid (D : V → V → Prop) (J : Finset ℕ) (v : ℕ → V) (c : ℕ × ℕ → ℝ) :=
  Set.InjOn v ↑J ∧ ∀ p ∈ pairs J, Link D (v p.1) (v p.2) (c p)

lemma Valid.sub {K J : Finset ℕ} {v : ℕ → V} {c : ℕ × ℕ → ℝ}
    (h : Valid D J v c) (hs : K ⊆ J) : Valid D K v c := by
  refine ⟨h.1.mono (show (↑K : Set ℕ) ⊆ ↑J from hs), fun p hp => h.2 p ?_⟩
  obtain ⟨⟨a,b⟩,d⟩ := pairs_mem.mp hp
  exact pairs_mem.mpr ⟨⟨hs a, hs b⟩,d⟩

lemma Valid.nn {J : Finset ℕ} {v : ℕ → V} {c : ℕ × ℕ → ℝ}
    (h : Valid D J v c) (p) (hp : p ∈ pairs J) : 0 ≤ c p := by
  obtain ⟨u,_,_,_,_,hu⟩ := h.2 p hp
  exact (energy_nn _).trans hu

lemma realize {J : Finset ℕ} {v : ℕ → V} {k : ℕ} (size : J.card = k)
    (inj : Set.InjOn v ↑J) (A : ℕ × ℕ → Finset V)
    (ha : ∀ p ∈ pairs J, via D (v p.1) (v p.2) (A p) ∧ Disjoint (A p) (J.image v))
    (hd : ∀ p ∈ pairs J, ∀ q ∈ pairs J, p ≠ q → Disjoint (A p) (A q)) :
    HasTT D k := by
  let e := J.orderEmbOfFin size
  let b i := v (e i)
  have hb (i) : e i ∈ J := J.orderEmbOfFin_mem size _
  have bi : Function.Injective b := fun i j eq => e.injective (inj (hb i) (hb j) eq)
  have m (i j) (h : i < j) : (e i,e j) ∈ pairs J :=
    pairs_mem.mpr ⟨⟨hb i,hb j⟩,e.strictMono h⟩
  have miss (i j) (h : i < j) (t) : b t ∉ A (e i,e j) :=
    fun ht => disjoint_left.mp (ha _ (m i j h)).2 ht (mem_image_of_mem v (hb t))
  have ex (p : Fin k × Fin k) : ∃ l, p.1 < p.2 →
      Follows D (b p.1) (b p.2) l ∧ (b p.1 :: (l ++ [b p.2])).Nodup ∧
      ∀ w ∈ l, w ∈ A (e p.1,e p.2) := by
    by_cases h : p.1 < p.2
    · obtain ⟨l,hl⟩ := (ha _ (m _ _ h)).1.simple
        (fun eq => (ne_of_lt h) (bi eq)) (miss _ _ h _) (miss _ _ h _)
      exact ⟨l,fun _ => hl⟩
    exact ⟨[],fun h' => (h h').elim⟩
  choose L hL using ex
  refine ⟨b,L,bi,fun i j h => ⟨(hL (i,j) h).1,(hL (i,j) h).2.1,
    fun t ht => miss _ _ h t ((hL (i,j) h).2.2 _ ht)⟩, ?_⟩
  intro i j p q hij hpq ne w hw hw'
  have diff : (e i,e j) ≠ (e p,e q) := by
    simpa only [ne_eq, Prod.mk.injEq, e.injective.eq_iff] using ne
  exact disjoint_left.mp (hd _ (m i j hij) _ (m p q hpq) diff)
    ((hL (i,j) hij).2.2 _ hw) ((hL (p,q) hpq).2.2 _ hw')

end

section

variable {V : Type} [Fintype V] [DecidableEq V]

variable {J K : Finset ℕ} {c : ℕ × ℕ → ℝ}

lemma pairs_mono (h : K ⊆ J) : pairs K ⊆ pairs J := by
  intro p hp
  obtain ⟨⟨a,b⟩,d⟩ := pairs_mem.mp hp
  exact pairs_mem.mpr ⟨⟨h a,h b⟩,d⟩

theorem pair_count (J : Finset ℕ) :
    2 * (pairs J).card = J.card * J.card - J.card := by
  let f : ℕ × ℕ → ℕ × ℕ := Prod.swap
  have hf : Function.Injective f := Prod.swap_injective
  have h (i j : ℕ) : (i,j) ∈ (pairs J).image f ↔ j ∈ J ∧ i ∈ J ∧ j < i := by
    rw [mem_image]
    constructor
    · rintro ⟨p,hp,e⟩
      have eq : p = (j,i) := hf e
      subst p
      simpa [and_assoc] using hp
    · intro a
      exact ⟨(j,i), by simpa [and_assoc] using a, rfl⟩
  have hd : Disjoint (pairs J) ((pairs J).image f) := by
    apply disjoint_left.mpr
    rintro ⟨i,j⟩ a b
    exact (not_lt_of_ge (pairs_mem.mp a).2.le) (h i j |>.mp b).2.2
  have he : pairs J ∪ (pairs J).image f = J.offDiag := by
    ext ⟨i,j⟩
    rw [mem_union,pairs_mem,h,mem_offDiag]
    simp only
    by_cases hi : i ∈ J <;> by_cases hj : j ∈ J <;> simp [hi,hj]
  have := congrArg Finset.card he
  rw [card_union_of_disjoint hd, card_image_of_injective _ hf, offDiag_card] at this
  omega

lemma pairs_ne (s : 2 ≤ J.card) : (pairs J).Nonempty := by
  have h := pair_count J
  have a := Nat.mul_le_mul_right J.card s
  exact Finset.card_pos.mp (by omega)

lemma shrink (J : Finset ℕ) (c : ℕ × ℕ → ℝ) (hj : 0 < J.card) :
    ∃ a ∈ J, (J.card:ℝ) * (∑ p ∈ pairs (J.erase a), c p) ≤
      (J.card - 2:ℝ) * (∑ p ∈ pairs J, c p) := by
  have expand (a : ℕ) : ∑ p ∈ pairs (J.erase a), c p =
      ∑ p ∈ pairs J, if a ≠ p.1 ∧ a ≠ p.2 then c p else 0 := by
    rw [← sum_filter]
    congr 1
    ext p
    simp only [pairs_mem,mem_filter,mem_erase]
    rw [ne_comm (a := a) (b := p.1),ne_comm (a := a) (b := p.2)]
    tauto
  by_contra! h
  have hsum := sum_lt_sum_of_nonempty (card_pos.mp hj) h
  simp_rw [expand] at hsum
  conv_rhs at hsum => rw [← mul_sum]
  have he : (∑ a ∈ J, ∑ p ∈ pairs J, if a ≠ p.1 ∧ a ≠ p.2 then c p else 0)
      = (J.card - 2:ℝ) * ∑ p ∈ pairs J, c p := by
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro p hp
    obtain ⟨⟨hi,hj'⟩,d⟩ := pairs_mem.mp hp
    have hq := mem_erase.mpr ⟨(ne_of_lt d).symm,hj'⟩
    have hm : 1 < J.card := by
      have := card_pos.mpr (show (J.erase p.1).Nonempty from ⟨_,hq⟩)
      rw [card_erase_of_mem hi] at this
      omega
    have eq : J.filter (fun a => a ≠ p.1 ∧ a ≠ p.2) = (J.erase p.1).erase p.2 := by
      ext
      simp only [mem_filter,mem_erase]
      tauto
    rw [← sum_filter,eq,sum_const,nsmul_eq_mul,card_erase_of_mem hq,card_erase_of_mem hi,
        Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [he,sum_const,nsmul_eq_mul] at hsum
  linarith

end

section

variable {V : Type} [Fintype V] [DecidableEq V]

variable {D : V → V → Prop} {J : Finset ℕ} {v : ℕ → V} {c : ℕ × ℕ → ℝ} {k : ℕ}

lemma reserve {u : V → ℝ} (hu : ∀ w, 0 ≤ u w) {x y : V}
    (hx : u x = 0) (hy : u y = 0) (ne : x ≠ y)
    {B : Finset V} (mx : x ∈ B) (my : y ∈ B) (size : B.card = k)
    (hk : 3 ≤ k) {a M : ℝ} (he : energy u ≤ a) (ha : a ≤ M)
    (hM : (k-2:ℝ)*M < 1) (ho : Offers (via D x y) u) :
    ∃ u' : V → ℝ, (∀ w, 0 ≤ u' w) ∧
      Offers (fun A => via D x y A ∧ Disjoint A B) u' ∧
      energy u' ≤ a / (1-((k:ℝ)-2)*M) := by
  let p := ∑ w ∈ B, u w
  let Q := ∑ w ∈ B, u w ^ 2
  let d := (k:ℝ) - 2
  have dp : 0 < d := sub_pos.mpr (by exact_mod_cast (show 2 < k by omega))
  have ymem : y ∈ B.erase x := mem_erase.mpr ⟨ne.symm,my⟩
  have sub (f : V → ℝ) (e : f x = 0) (e' : f y = 0) :
      ∑ w ∈ (B.erase x).erase y, f w = ∑ w ∈ B, f w := by
    rw [← sum_erase_add _ f mx, ← sum_erase_add _ f ymem, e, e',add_zero,add_zero]
  have cs : p^2 ≤ d * Q := by
    have h := sum_mul_sq_le_sq_mul_sq ((B.erase x).erase y) (fun _ => (1:ℝ)) u
    have size' : (((B.erase x).erase y).card:ℝ) = d := by
      rw [card_erase_of_mem ymem, card_erase_of_mem mx,size]
      unfold d
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
      push_cast
      ring
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, size',
      sub u hx hy,sub (fun w => u w ^ 2) (by simp [hx]) (by simp [hy])] at h
    exact h
  have ql : Q ≤ a := (sum_le_sum_of_subset_of_nonneg (subset_univ B)
    (fun _ _ _ => sq_nonneg _)).trans he
  have an := (energy_nn _).trans he
  have dm : d*M < 1 := hM
  have da := (mul_le_mul_of_nonneg_left ha dp.le).trans_lt dm
  have pp : p < 1 := by nlinarith [mul_le_mul_of_nonneg_left ql dp.le]
  refine ⟨_,restrict_nn hu B pp,avoid hu ho B rfl pp,?_⟩
  rw [energy_restrict]
  change (energy u-Q)/(1-p)^2 ≤ a/(1-d*M)
  have pp' := sub_pos.mpr pp
  calc
    _ ≤ (a-Q)/(1-p)^2 := by gcongr
    _ ≤ a/(1-d*a) := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      apply le_of_mul_le_mul_left _ dp
      have h1 := mul_le_mul_of_nonneg_right cs (sub_nonneg.mpr da.le)
      nlinarith [sq_nonneg (p-d*a)]
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      exact mul_le_mul_of_nonneg_left (by nlinarith) an

theorem select_small (h : Valid D J v c) (size : J.card = k) (hk : 3 ≤ k)
    (M : ℝ) (hm : ∀ p ∈ pairs J, c p ≤ M)
    (bound : 2 * (∑ p ∈ pairs J, c p) + ((k:ℝ)-2)*M < 1) :
    HasTT D k := by
  have sn : 0 ≤ ∑ p ∈ pairs J, c p := sum_nonneg h.nn
  have dm : ((k:ℝ)-2)*M < 1 := by linarith
  let P (p : ℕ × ℕ) (A : Finset V) := via D (v p.1) (v p.2) A ∧ Disjoint A (J.image v)
  have get (p) (hp : p ∈ pairs J) :
      ∃ u : V → ℝ, (∀ w, 0 ≤ u w) ∧ Offers (P p) u ∧
        energy u ≤ c p / (1-((k:ℝ)-2)*M) := by
    obtain ⟨u,hu,hx,hy,ho,hc⟩ := h.2 p hp
    obtain ⟨⟨a,b⟩,d⟩ := pairs_mem.mp hp
    exact reserve hu hx hy (fun e => (ne_of_lt d) (h.1 a b e))
      (mem_image_of_mem v a) (mem_image_of_mem v b)
      ((card_image_of_injOn h.1).trans size) hk hc (hm p hp) dm ho
  choose! u hu using get
  have su : (∑ p ∈ pairs J, energy (u p)) < 1/2 := by
    refine (sum_le_sum fun p hp => (hu p hp).2.2).trans_lt ?_
    rw [← dsum,div_lt_iff₀ (by linarith)]
    linarith
  obtain ⟨A,ha,hd⟩ := packing (pairs J) P u (fun p hp => (hu p hp).1)
    (fun p hp => (hu p hp).2.1) su
  exact realize size h.1 A ha hd

end

section

variable {V : Type} [Fintype V] [DecidableEq V]

variable {D : V → V → Prop} {J : Finset ℕ} {v : ℕ → V} {c : ℕ × ℕ → ℝ} {k : ℕ}

lemma peel (hk : 3 ≤ k) (h : Valid D J v c) (sz : k ≤ J.card)
    {m S : ℝ} (m0 : (J.card:ℝ) ≤ m)
    (st : ∀ p ∈ pairs J, (∑ q ∈ pairs J, c q) + (m-J.card)*c p ≤ S)
    (small : 2*S < 1) (extra : (k:ℝ)*S < m-k+1) :
    HasTT D k := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    obtain ⟨p,hp,hmax⟩ := (pairs J).exists_max_image c (pairs_ne (by omega))
    by_cases eq : J.card = k
    · apply select_small h eq hk _ hmax
      have a := st p hp
      rw [eq] at a
      have b : c p ≤ ∑ q ∈ pairs J, c q := single_le_sum h.nn hp
      by_cases low : (k:ℝ)*c p < 1
      · by_cases d : 2*(m-k) ≥ (k:ℝ)-2
        · nlinarith [mul_le_mul_of_nonneg_right d (h.nn p hp)]
        · have pos : (k:ℝ) > 0 := by exact_mod_cast (show 0 < k by omega)
          apply lt_of_mul_lt_mul_left _ pos.le
          nlinarith only [mul_le_mul_of_nonneg_left a pos.le, extra,
            mul_lt_mul_of_pos_left low (show 0 < (k:ℝ)-2-2*(m-k) by linarith)]
      · have bound : 1 ≤ (k:ℝ)*c p := le_of_not_gt low
        have pos : 0 ≤ (k:ℝ) := by positivity
        rw [eq] at m0
        nlinarith only [mul_le_mul_of_nonneg_left bound (show 0 ≤ m-k+1 by linarith),
          extra, mul_le_mul_of_nonneg_left (show (1+m-k)*c p ≤ S by linarith) pos]
    · have mem := (pairs_mem.mp hp).1.1
      have count : ((J.erase p.1).card:ℝ) = J.card - 1 := by
        rw [card_erase_of_mem mem, Nat.cast_sub (by omega),Nat.cast_one]
      refine ih _ (erase_ssubset mem) (h.sub (erase_subset _ _))
        (by rw [card_erase_of_mem mem]; omega) (by rw [count]; linarith) ?_
      intro q hq
      have sub : pairs (J.erase p.1) ⊆ (pairs J).erase p := by
        intro w hw
        refine mem_erase.mpr ⟨?_, pairs_mono (erase_subset _ _) hw⟩
        rintro rfl
        exact (mem_erase.mp (pairs_mem.mp hw).1.1).1 rfl
      have smaller := sum_le_sum_of_subset_of_nonneg sub
        (fun w hw _ => h.nn w (mem_erase.mp hw).2)
      have maxq := hmax q (mem_erase.mp (sub hq)).2
      rw [count]
      linarith only [smaller, maxq, st q (mem_erase.mp (sub hq)).2, sum_erase_add _ c hp]

lemma trim (hk : 3 ≤ k) (h : Valid D J v c) (sz : k ≤ J.card)
    (small : 2*(∑ q ∈ pairs J, c q) < 1)
    (extra : (k:ℝ)*(∑ q ∈ pairs J, c q) < (J.card:ℝ)-k+1) :
    HasTT D k :=
  peel hk h sz le_rfl (fun _ _ => by simp) small extra

lemma thin (hk : 3 ≤ k) (h : Valid D J v c) {r : ℕ} (kr : k ≤ r)
    (kr' : (k:ℝ) ≤ 2*((r:ℝ)-k+1)) (sz : r < J.card)
    (bound : 2*(∑ p ∈ pairs J, c p)*(r:ℝ)^2 ≤ (J.card:ℝ)^2) : HasTT D k := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    obtain ⟨a,ha,hc⟩ := shrink J c (by omega)
    have e := h.sub (erase_subset a J)
    have eq : ((J.erase a).card:ℝ) = J.card - 1 := by
      rw [card_erase_of_mem ha,Nat.cast_sub (by omega),Nat.cast_one]
    have h2 : 2 ≤ (J.card:ℝ) := by exact_mod_cast (show 2 ≤ J.card by omega)
    have lt : 2*(∑ p ∈ pairs (J.erase a), c p)*(r:ℝ)^2 < ((J.erase a).card:ℝ)^2 := by
      rw [eq]
      apply lt_of_mul_lt_mul_left _ (by linarith : (0:ℝ) ≤ J.card)
      nlinarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (r:ℝ)),
        mul_le_mul_of_nonneg_left bound (show (0:ℝ) ≤ J.card-2 by linarith),h2]
    by_cases st : r < (J.erase a).card
    · exact ih _ (erase_ssubset ha) e st lt.le
    have sz' : (J.erase a).card = r := by rw [card_erase_of_mem ha] at *; omega
    rw [sz'] at lt
    have hlt := lt_of_mul_lt_mul_right (show 2*(∑ p ∈ pairs (J.erase a), c p)*(r:ℝ)^2 <
        1*(r:ℝ)^2 by simpa using lt) (sq_nonneg _)
    refine trim hk e (by omega) hlt ?_
    rw [sz']
    have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    linarith only [mul_lt_mul_of_pos_left hlt kp, kr']

theorem select_total (hk : 3 ≤ k) (h : Valid D J v c)
    (bound : (9*(k:ℝ)/8)*(∑ p ∈ pairs J, c p) ≤ J.card - (k:ℝ)) :
    HasTT D k := by
  have kn : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have nn : 0 ≤ ∑ p ∈ pairs J, c p := sum_nonneg h.nn
  have le : (k:ℝ) ≤ J.card := by nlinarith
  have sz : k ≤ J.card := by exact_mod_cast le
  let r := 3*k/2
  have kr : k ≤ r := by unfold r; omega
  have rl : 3*(k:ℝ) ≤ 2*r+1 := by exact_mod_cast (show 3*k ≤ 2*r+1 by unfold r; omega)
  have ru : 2*(r:ℝ) ≤ 3*k := by exact_mod_cast (show 2*r ≤ 3*k by unfold r; omega)
  by_cases big : r < J.card
  · refine thin hk h kr (by linarith) big ?_
    have aux : 4*(r:ℝ)^2 ≤ 9*(k:ℝ)^2 := by nlinarith [show (0:ℝ) ≤ r by positivity]
    nlinarith only [mul_le_mul_of_nonneg_right aux nn, mul_le_mul_of_nonneg_left bound kn.le,
      sq_nonneg ((J.card:ℝ)-2*k)]
  have jle : (J.card:ℝ) ≤ r := by exact_mod_cast (le_of_not_gt big)
  refine trim hk h sz ?_ ?_
  · apply lt_of_mul_lt_mul_left _ kn.le
    linarith
  · nlinarith

end

section

variable {V : Type} [Fintype V] [DecidableEq V]

structure Family (V : Type) where
  s : Finset ℕ
  ne : s.Nonempty
  A : ℕ → Finset V

def Family.freq (F : Family V) (w : V) : ℝ :=
  (∑ i ∈ F.s, if w ∈ F.A i then (1:ℝ) else 0) / F.s.card

def Family.cost (F : Family V) : ℝ :=
  (∑ i ∈ F.s, ∑ j ∈ F.s, ((F.A i ∩ F.A j).card : ℝ)) / (F.s.card : ℝ)^2

theorem Family.cost_eq (F : Family V) : F.cost = energy F.freq := by
  let m (w : V) (i : ℕ) : ℝ := if w ∈ F.A i then 1 else 0
  have h (i j : ℕ) : ((F.A i ∩ F.A j).card : ℝ) = ∑ w, m w i * m w j := by
    have h' : (F.A i ∩ F.A j) = univ.filter fun w => w ∈ F.A i ∧ w ∈ F.A j := by
      ext; simp
    rw [h',← sum_boole]
    apply sum_congr rfl
    intro w _
    unfold m
    split_ifs <;> simp_all
  unfold Family.cost energy Family.freq
  simp only [div_pow,← dsum]
  congr 1
  simp_rw [h]
  rw [sum_comm]
  conv_lhs =>
    arg 2
    ext j
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  simp only [sq,sum_mul,mul_sum,m]

lemma Family.freq_nn (F : Family V) (w : V) : 0 ≤ F.freq w := by
  unfold Family.freq
  exact div_nonneg (sum_nonneg fun i _ => by split <;> norm_num) (by positivity)

lemma Family.offers (F : Family V) : Offers (fun A => ∃ i ∈ F.s, F.A i = A) F.freq :=
  of_family F.s F.ne F.A (fun i hi => ⟨i,hi,rfl⟩)

theorem family_packing {I : Type} [DecidableEq I] (J : Finset I) (F : I → Family V)
    (hc : (∑ i ∈ J, (F i).cost) < 1/2) :
    ∃ A : I → Finset V, (∀ i ∈ J, ∃ n ∈ (F i).s, (F i).A n = A i) ∧
      ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (A i) (A j) := by
  simp_rw [Family.cost_eq] at hc
  exact packing J _ (fun i => (F i).freq) (fun i _ => (F i).freq_nn)
    (fun i _ => (F i).offers) hc

def Family.Paths (F : Family V) (D : V → V → Prop) (x y : V) : Prop :=
  ∀ i ∈ F.s, ∃ l, Follows D x y l ∧ (x :: (l ++ [y])).Nodup ∧ l.toFinset = F.A i

theorem Family.link (F : Family V) {D : V → V → Prop} {x y : V}
    (h : F.Paths D x y) : Link D x y F.cost := by
  have misses (i) (hi : i ∈ F.s) : x ∉ F.A i ∧ y ∉ F.A i := by
    obtain ⟨l,_,nd,e⟩ := h i hi
    have a := List.nodup_cons.mp nd
    rw [← e]
    simp only [List.mem_toFinset]
    exact ⟨fun he => a.1 (List.mem_append.mpr (.inl he)),
      fun he => (List.nodup_append.mp a.2).2.2 he (by simp)⟩
  have zero (z) (hz : ∀ i ∈ F.s, z ∉ F.A i) : F.freq z = 0 := by
    unfold Family.freq
    rw [sum_eq_zero fun i hi => if_neg (hz i hi),zero_div]
  refine ⟨F.freq,F.freq_nn,zero _ (fun i hi => (misses i hi).1),
    zero _ (fun i hi => (misses i hi).2),?_, F.cost_eq.ge⟩
  apply of_family F.s F.ne F.A
  intro i hi
  obtain ⟨l,p,_,e⟩ := h i hi
  exact ⟨l,p,fun w hw => e ▸ List.mem_toFinset.mpr hw⟩

theorem family_branches {D : V → V → Prop} {J : Finset ℕ} {v : ℕ → V}
    (inj : Set.InjOn v ↑J) (F : ℕ × ℕ → Family V)
    (paths : ∀ p ∈ pairs J, (F p).Paths D (v p.1) (v p.2))
    {k : ℕ} (hk : 3 ≤ k)
    (h : (J.card = k ∧ ∃ M : ℝ, (∀ p ∈ pairs J, (F p).cost ≤ M) ∧
        2 * (∑ p ∈ pairs J, (F p).cost) + ((k:ℝ)-2)*M < 1) ∨
      (k:ℝ) ≤ J.card - (9*(k:ℝ)/8) * (∑ p ∈ pairs J, (F p).cost)) :
    HasTT D k := by
  have val : Valid D J v (fun p => (F p).cost) :=
    ⟨inj,fun p hp => (F p).link (paths p hp)⟩
  rcases h with ⟨n,M,hm,b⟩ | b
  · exact select_small val n hk M hm b
  · exact select_total hk val (by linarith)

end

/-! ## 3. Trees of directed walks -/

section

variable {V : Type} [Fintype V] [DecidableEq V]

namespace Walks

def seen (x : V) (p : ℕ → List V) (y : V) (i : ℕ) : ℝ :=
  if y = x then 0 else if y ∈ p i then 1 else 0

def mass (L : Finset ℕ) (x : V) (p : ℕ → List V) (y : V) :=
  ∑ i ∈ L, seen x p y i

def visits (L : Finset ℕ) (x : V) (p : ℕ → List V) (y : V) :=
  mass L x p y / L.card

def prior (w y : V) : List V → ℝ
  | [] => 0
  | z :: l => if z = y then 0 else if z = w then
      (if y ∈ l then 1 else 0) else prior w y l

def q (L : Finset ℕ) (x : V) (p : ℕ → List V) (w y : V) : ℝ :=
  if w = x then 0 else ∑ i ∈ L, prior w y (p i)

def block (L : Finset ℕ) (b : ℕ → ℕ) (j : ℕ) := L.filter (fun i => b i = j)

inductive Bounded (D : V → V → Prop) (a e : ℝ) :
    Finset ℕ → V → (ℕ → List V) → Prop
  | leaf (x : V) (i : ℕ) (p : ℕ → List V) (nil : p i = []) :
      Bounded D a e {i} x p
  | node (L : Finset ℕ) (x : V) (p : ℕ → List V) (ne : L.Nonempty)
      (b : ℕ → ℕ) (z : ℕ → V) (t : ℕ → ℕ → List V)
      (arc : ∀ j ∈ L.image b, D x (z j))
      (join : ∀ j ∈ L.image b, ∀ i ∈ block L b j, p i = z j :: t j i)
      (sub : ∀ j ∈ L.image b, Bounded D a e (block L b j) (z j) (t j))
      (cap : ∀ y, visits L x p y ≤ a)
      (bound : energy (visits L x p) ≤ e) : Bounded D a e L x p

variable {D : V → V → Prop} {a e : ℝ} {x : V} {p : ℕ → List V} {L : Finset ℕ}

lemma data (ha : 0 < a) (he : 0 < e) (T : Bounded D a e L x p) :
    L.Nonempty ∧ (∀ y, visits L x p y ≤ a) ∧ energy (visits L x p) ≤ e := by
  cases T with
  | leaf x i p nil =>
    have hz : visits {i} x p = fun _ => 0 := by
      funext y
      simp only [visits,mass,sum_singleton,seen,nil]
      simp
    rw [hz]
    exact ⟨singleton_nonempty _, fun _ => ha.le, by simpa [energy] using he.le⟩
  | node _ _ _ ne _ _ _ _ _ _ cap bound => exact ⟨ne,cap,bound⟩

lemma mass_nn (L : Finset ℕ) (x : V) (p : ℕ → List V) (w : V) :
    0 ≤ mass L x p w :=
  sum_nonneg fun i _ => by unfold seen; split_ifs <;> norm_num

lemma prior_nn (w y : V) (l : List V) : 0 ≤ prior w y l := by
  induction l with
  | nil => simp [prior]
  | cons z l ih => rw [prior]; split_ifs <;> first | exact ih | norm_num

lemma q_nn (L : Finset ℕ) (x : V) (p : ℕ → List V) (w y : V) :
    0 ≤ q L x p w y := by
  unfold q
  split
  · exact le_rfl
  exact sum_nonneg fun i _ => prior_nn _ _ _

lemma scale (L : Finset ℕ) (x : V) (p : ℕ → List V) (ne : L.Nonempty) (y : V) :
    (L.card : ℝ) * visits L x p y = mass L x p y := by
  have hp : 0 < (L.card : ℝ) := by exact_mod_cast card_pos.mpr ne
  rw [visits,mul_div_cancel₀ _ hp.ne']

lemma rows (ha : 0 < a) (he : 0 < e) (T : Bounded D a e L x p) (w : V) :
    (∀ y, q L x p w y ≤ mass L x p w * a) ∧
      energy (q L x p w) ≤ (mass L x p w)^2 * e := by
  induction T with
  | leaf x i p nil =>
    simp only [q,energy,mass,sum_singleton,seen,nil,prior]
    simp
  | node L x p ne b z t arc join sub cap bound ih =>
    by_cases wx : w = x
    · subst w; simp [q,energy,mass,seen]
    let J := L.image b
    let s j := block L b j
    let m j := mass (s j) x p w
    let Q j y := q (s j) x p w y
    have mn (j) : 0 ≤ m j := mass_nn _ _ _ _
    have splitSum (f : ℕ → ℝ) : ∑ j ∈ J, ∑ i ∈ s j, f i = ∑ i ∈ L, f i :=
      sum_fiberwise_of_maps_to (fun _ hi => mem_image_of_mem b hi) f
    have em : ∑ j ∈ J, m j = mass L x p w := splitSum _
    have eq (y : V) : ∑ j ∈ J, Q j y = q L x p w y := by
      simp only [Q,q,if_neg wx]
      exact splitSum _
    have h (j) (hj : j ∈ J) : (∀ y, Q j y ≤ m j * a) ∧
        energy (Q j) ≤ (m j)^2 * e := by
      have path := join j hj
      by_cases e1 : z j = w
      · have cm : m j = ((s j).card : ℝ) := by
          calc
            _ = ∑ _i ∈ s j, (1:ℝ) := sum_congr rfl fun i hi => by
              simp [seen,wx,path i hi,e1]
            _ = _ := by simp
        obtain ⟨hn,hc,hs⟩ := data ha he (sub j hj)
        have ef (y) : Q j y = m j * visits (s j) (z j) (t j) y := by
          rw [cm,scale _ _ _ hn]
          simp only [Q,q,if_neg wx,mass]
          apply sum_congr rfl
          intro i hi
          rw [path i hi,prior,seen,e1]
          simp [eq_comm]
        refine ⟨fun y => by rw [ef]; exact mul_le_mul_of_nonneg_left (hc y) (mn j), ?_⟩
        unfold energy
        simp_rw [ef,mul_pow,← mul_sum]
        exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)
      · have cm : m j = mass (s j) (z j) (t j) w := by
          apply sum_congr rfl
          intro i hi
          simp [seen,path i hi,wx,Ne.symm e1]
        have le (y) : Q j y ≤ q (s j) (z j) (t j) w y := by
          simp only [Q,q,if_neg wx,if_neg (Ne.symm e1)]
          apply sum_le_sum
          intro i hi
          rw [path i hi,prior,if_neg e1]
          split
          · exact prior_nn _ _ _
          · exact le_rfl
        rw [cm]
        exact ⟨fun y => (le y).trans ((ih j hj).1 y),
          le_trans (sum_le_sum fun y _ => pow_le_pow_left₀ (q_nn _ _ _ _ _) (le y) 2)
            (ih j hj).2⟩
    constructor
    · intro y
      rw [← eq,← em,sum_mul]
      exact sum_le_sum fun j hj => (h j hj).1 y
    · have hq := l2sum J univ Q (fun j => m j * Real.sqrt e)
        (fun j _ => mul_nonneg (mn j) (Real.sqrt_nonneg _))
        (fun j hj => by rw [mul_pow,Real.sq_sqrt he.le]; exact (h j hj).2)
      simp_rw [eq,← sum_mul,em,mul_pow,Real.sq_sqrt he.le] at hq
      exact hq

end Walks

end

section

variable {V : Type} [Fintype V] [DecidableEq V]

namespace Walks
variable {D : V → V → Prop} {a e : ℝ} {x : V} {p : ℕ → List V} {L : Finset ℕ}

def reaching (L : Finset ℕ) (x : V) (p : ℕ → List V) (y : V) :=
  L.filter (fun i => y ≠ x ∧ y ∈ p i)

def Admissible (L : Finset ℕ) (x : V) (p : ℕ → List V) (A : V → ℕ → Finset V) :=
  ∀ y, ∀ i ∈ reaching L x p y, ∀ w ∈ A y i, w ≠ x ∧ prior w y (p i) = 1

lemma prefix_exists (T : Bounded D a e L x p) (y : V) :
    ∀ i ∈ L, y ∈ p i → ∃ l, Follows D x y l ∧ ∀ w ∈ l, prior w y (p i) = 1 := by
  induction T with
  | leaf x i p nil => simp [nil]
  | node L x p ne b z t arc join sub cap bound ih =>
    intro i hi hy
    have hj := mem_image_of_mem b hi
    have hb : i ∈ block L b (b i) := mem_filter.mpr ⟨hi,rfl⟩
    have hp := join _ hj i hb
    rw [hp] at hy ⊢
    by_cases same : z (b i) = y
    · exact ⟨[],by rw [Follows,← same]; exact arc _ hj,by simp⟩
    have mem := (List.mem_cons.mp hy).resolve_left (Ne.symm same)
    obtain ⟨l,hl,h⟩ := ih _ hj i hb mem
    refine ⟨z (b i) :: l,⟨arc _ hj,hl⟩,?_⟩
    intro w hw
    rw [prior,if_neg same]
    split
    · simp [mem]
    · rename_i nw
      exact h w ((List.mem_cons.mp hw).resolve_left (Ne.symm nw))

lemma prior_self (y : V) (l : List V) : prior y y l = 0 := by
  induction l with
  | nil => rfl
  | cons z l ih => by_cases h : z = y <;> simp [prior,h,ih]

theorem choose_paths (T : Bounded D a e L x p) :
    ∃ A, Admissible L x p A ∧ ∀ y, ∀ i ∈ reaching L x p y,
      ∃ l, Follows D x y l ∧ (x :: (l ++ [y])).Nodup ∧ l.toFinset = A y i := by
  have ex (y) (i) (hi : i ∈ reaching L x p y) :
      ∃ l, Follows D x y l ∧ (x :: (l ++ [y])).Nodup ∧
        ∀ w ∈ l, w ≠ x ∧ prior w y (p i) = 1 := by
    obtain ⟨a,ne,mem⟩ := mem_filter.mp hi
    obtain ⟨u,hu,hp⟩ := prefix_exists T y i a mem
    have v : via D x y u.toFinset := ⟨u,hu,fun _ h => List.mem_toFinset.mpr h⟩
    have hy : y ∉ u.toFinset.erase x := by
      intro h
      have hh := hp y (List.mem_toFinset.mp (mem_erase.mp h).2)
      simp [prior_self] at hh
    obtain ⟨l,hl,hn,sub⟩ := v.eraseStart.simple (Ne.symm ne) (by simp) hy
    exact ⟨l,hl,hn,fun w hw => ⟨(mem_erase.mp (sub w hw)).1,
      hp w (List.mem_toFinset.mp (mem_erase.mp (sub w hw)).2)⟩⟩
  choose! l hl hn hh using ex
  exact ⟨fun y i => (l y i).toFinset,
    fun y i hi w h => hh y i hi w (List.mem_toFinset.mp h),
    fun y i hi => ⟨l y i,hl y i hi,hn y i hi,rfl⟩⟩

def leafCost (L : Finset ℕ) (x : V) (p : ℕ → List V) (A : V → ℕ → Finset V) (y : V) :=
  if h : (reaching L x p y).Nonempty then
    Family.cost ⟨reaching L x p y,h,A y⟩ else 0

lemma reach_card (L : Finset ℕ) (x : V) (p : ℕ → List V) (y : V) :
    ((reaching L x p y).card : ℝ) = mass L x p y := by
  by_cases hy : y = x
  · simp [reaching,mass,seen,hy]
  simp [reaching,mass,seen,hy]

lemma dominated {A : V → ℕ → Finset V} (h : Admissible L x p A) (y : V) :
    mass L x p y ^ 2 * leafCost L x p A y ≤ ∑ w, q L x p w y ^ 2 := by
  unfold leafCost
  split
  · rename_i hn
    let F : Family V := ⟨reaching L x p y,hn,A y⟩
    change mass L x p y ^ 2 * F.cost ≤ _
    rw [F.cost_eq,energy,mul_sum]
    apply sum_le_sum
    intro w _
    rw [← mul_pow]
    have eq : mass L x p y * F.freq w =
        ∑ i ∈ reaching L x p y, if w ∈ A y i then (1:ℝ) else 0 := by
      have hp : 0 < (F.s.card : ℝ) := by exact_mod_cast card_pos.mpr F.ne
      rw [Family.freq,← reach_card]
      exact mul_div_cancel₀ _ hp.ne'
    apply pow_le_pow_left₀ (mul_nonneg (mass_nn _ _ _ _) (F.freq_nn _))
    rw [eq,q]
    by_cases d : w = x
    · rw [if_pos d]
      exact le_of_eq (sum_eq_zero fun i hi => if_neg fun hw => (h y i hi w hw).1 d)
    rw [if_neg d]
    unfold reaching
    rw [sum_filter]
    apply sum_le_sum
    intro i hi
    split
    · rename_i cond
      split
      · rename_i hw
        exact (h y i (mem_filter.mpr ⟨hi,cond⟩) w hw).2.ge
      · exact prior_nn _ _ _
    · exact prior_nn _ _ _
  · rw [mul_zero]
    exact sum_nonneg fun _ _ => sq_nonneg _

theorem path_cost (ha : 0 < a) (he : 0 < e) (T : Bounded D a e L x p)
    {A : V → ℕ → Finset V} (h : Admissible L x p A) :
    (∀ y, visits L x p y ^ 2 * leafCost L x p A y ≤ a^2*e) ∧
    (∑ y, visits L x p y ^ 2 * leafCost L x p A y) ≤ e^2 := by
  obtain ⟨ne,_,bound⟩ := data ha he T
  have hp : 0 < (L.card : ℝ) := by exact_mod_cast card_pos.mpr ne
  have hm : ∑ w, mass L x p w ^ 2 ≤ (L.card:ℝ)^2*e := by
    have hh := mul_le_mul_of_nonneg_left bound (sq_nonneg (L.card:ℝ))
    unfold energy at hh
    simp_rw [mul_sum,← mul_pow,scale _ _ _ ne] at hh
    exact hh
  have d (y) : (L.card:ℝ)^2 * (visits L x p y ^ 2 * leafCost L x p A y) ≤
      ∑ w, q L x p w y ^ 2 := by
    rw [← mul_assoc,← mul_pow,scale _ _ _ ne]
    exact dominated h y
  constructor
  · intro y
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    calc
      _ ≤ ∑ w, q L x p w y ^ 2 := d y
      _ ≤ ∑ w, mass L x p w ^ 2 * a^2 := sum_le_sum fun w _ => by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (q_nn _ _ _ _ _) ((rows ha he T w).1 y) _
      _ ≤ _ := by
        rw [← sum_mul]
        convert mul_le_mul_of_nonneg_right hm (sq_nonneg a) using 1
        ring
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    rw [mul_sum]
    calc
      _ ≤ ∑ y, ∑ w, q L x p w y ^ 2 := sum_le_sum fun y _ => d y
      _ = ∑ w, energy (q L x p w) := sum_comm
      _ ≤ ∑ w, mass L x p w ^ 2 * e := sum_le_sum fun w _ => (rows ha he T w).2
      _ ≤ _ := by
        rw [← sum_mul,sq e,←mul_assoc]
        exact mul_le_mul_of_nonneg_right hm he.le

end Walks

end

section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {D : V → V → Prop} {a e : ℝ} {x : V} {g : V → ℝ}

def hit (z y : V) : ℝ := if z = y then 1 else 0
lemma hit_nonneg (z y : V) : 0 ≤ hit z y := by unfold hit; split <;> norm_num

def grow (x : V) (R : Finset V) (G : V → V → ℝ) (y : V) : ℝ :=
  if y = x then 0 else (∑ z ∈ R, (G z y + hit z y)) / R.card

theorem grow_mul (R : Finset V) (G : V → V → ℝ) (hr : R.Nonempty)
    {y : V} (hy : y ≠ x) :
    grow x R G y * R.card = ∑ z ∈ R, (G z y + hit z y) := by
  have hp : 0 < (R.card:ℝ) := by exact_mod_cast card_pos.mpr hr
  rw [grow, if_neg hy, div_mul_cancel₀ _ hp.ne']

inductive Tree (D : V → V → Prop) (a e : ℝ) : V → (V → ℝ) → Prop
  | leaf (x : V) (ha : 0 < a) : Tree D a e x (fun _ => 0)
  | node (x : V) (R : Finset V) (G : V → V → ℝ) (hr : R.Nonempty)
      (arc : ∀ z ∈ R, D x z) (no : x ∉ R)
      (ts : ∀ z, Tree D a e z (G z))
      (small : ∀ z, energy (G z) < e)
      (cap : ∀ y, grow x R G y ≤ a) :
      Tree D a e x (grow x R G)

theorem Tree.bounds (t : Tree D a e x g) :
    g x = 0 ∧ (∀ y, 0 ≤ g y) ∧ ∀ y, g y ≤ a := by
  induction t with
  | leaf x ha => exact ⟨rfl, fun _ => le_rfl, fun _ => ha.le⟩
  | node x R G hr arc no ts small cap ih =>
    refine ⟨by simp [grow], ?_, cap⟩
    intro y
    unfold grow
    split
    · exact le_rfl
    exact div_nonneg (sum_nonneg fun z _ =>
      add_nonneg ((ih z).2.1 _) (hit_nonneg _ _)) (by positivity)

def send (G : V → V → ℝ) (Q : V → V → V → ℝ) (z w y : V) :=
  if z = w then G z y else Q z w y

def flow (x : V) (R : Finset V) (G : V → V → ℝ) (Q : V → V → V → ℝ) (w y : V) :=
  if w = x then 0 else (∑ z ∈ R, send G Q z w y) / R.card

def Routes (D : V → V → Prop) (x : V) (g : V → ℝ) (q : V → V → ℝ) :=
  ∀ y, 0 < g y → ∀ f : V → ℝ, (∀ w, 0 ≤ f w) → ∀ r : ℝ,
    (∑ w, q w y * f w) < g y * r → ∃ A, via D x y A ∧ (∑ w ∈ A, f w) < r

structure Traffic (D : V → V → Prop) (a e : ℝ) (x : V) (g : V → ℝ)
    (q : V → V → ℝ) : Prop where
  nn : ∀ w y, 0 ≤ q w y
  start : ∀ y, q x y = 0
  diag : ∀ w, q w w = 0
  cap : ∀ w y, q w y ≤ g w * a
  total : ∀ w, energy (q w) ≤ (g w)^2 * e
  route : Routes D x g q

lemma extendRoutes (R : Finset V) (G : V → V → ℝ) (Q : V → V → V → ℝ)
    (hr : R.Nonempty) (arc : ∀ z ∈ R, D x z)
    (ts : ∀ z, Tree D a e z (G z))
    (ht : ∀ z, Traffic D a e z (G z) (Q z)) :
    Routes D x (grow x R G) (flow x R G Q) := by
  intro y hy f hf r hlt
  have ne : y ≠ x := by rintro rfl; simp [grow] at hy
  have pos : 0 < (R.card:ℝ) := by exact_mod_cast card_pos.mpr hr
  let F w := if w = x then 0 else f w
  have fn (w) : 0 ≤ F w := by unfold F; split; exact le_rfl; apply hf
  have ev : (∑ w, flow x R G Q w y * f w) * R.card =
      ∑ z ∈ R, ∑ w, send G Q z w y * F w := by
    rw [sum_mul,sum_comm]
    apply sum_congr rfl
    intro w _
    by_cases eq : w = x
    · simp [F,flow,eq]
    simp only [F,flow,eq,if_false,← sum_mul]
    field_simp
  have tt := mul_lt_mul_of_pos_right hlt pos
  rw [ev, mul_right_comm (grow x R G y), grow_mul R G hr ne, sum_mul] at tt
  obtain ⟨z,hz,hz'⟩ := exists_lt_of_sum_lt tt
  have es : ∑ w, send G Q z w y * F w =
      G z y * F z + ∑ w, Q z w y * F w := by
    simp only [send, ite_mul]
    rw [← add_sum_erase _ (fun w => (if z = w then G z y * F w else Q z w y * F w)) (mem_univ z),
        ← add_sum_erase _ (fun w => Q z w y * F w) (mem_univ z)]
    simp only [if_true,(ht z).start,zero_mul,zero_add]
    exact congrArg (_ + ·) (sum_congr rfl fun w hw => if_neg (mem_erase.mp hw).1.symm)
  rw [es] at hz'
  have nn : 0 ≤ ∑ w, Q z w y * F w :=
    sum_nonneg fun w _ => mul_nonneg ((ht z).nn w y) (fn w)
  by_cases eq : z = y
  · subst z
    rw [hit,if_pos rfl,(ts y).bounds.1] at hz'
    exact ⟨∅,⟨[], arc _ hz, by simp⟩, by rw [sum_empty]; linarith⟩
  rw [hit,if_neg eq,add_zero] at hz'
  have gp : 0 < G z y := lt_of_le_of_ne ((ts z).bounds.2.1 _) (by
    intro he; rw [← he, zero_mul, zero_mul] at hz'; linarith)
  obtain ⟨A,⟨L,hl,sub⟩,sumA⟩ := (ht z).route y gp F fn (r-F z) (by linarith)
  have vv : via D x y (insert z A) := by
    refine ⟨z :: L, ⟨arc _ hz,hl⟩, ?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with e'|e'
    · exact mem_insert.mpr (.inl e')
    exact mem_insert.mpr (.inr (sub _ e'))
  refine ⟨_,vv.eraseStart,?_⟩
  calc
    _ = ∑ w ∈ (insert z A).erase x, F w := sum_congr rfl fun w hw =>
        (if_neg (mem_erase.mp hw).1 : F w = f w).symm
    _ ≤ ∑ w ∈ insert z A, F w := sum_le_sum_of_subset_of_nonneg
        (erase_subset _ _) (fun w _ _ => fn _)
    _ ≤ F z + ∑ w ∈ A, F w := by
      by_cases m : z ∈ A
      · rw [insert_eq_of_mem m]; exact le_add_of_nonneg_left (fn z)
      rw [sum_insert m]
    _ < _ := by linarith

end

section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {D : V → V → Prop} {a e : ℝ} {x : V} {g : V → ℝ}

lemma traffic_exists (ha : 0 < a) (he : 0 < e) (T : Tree D a e x g) :
    ∃ q, Traffic D a e x g q := by
  induction T with
  | leaf x hp =>
    refine ⟨fun _ _ => 0, ?_⟩
    constructor <;> simp [energy,Routes]
  | node x R G hr arc no ts small cap ih =>
    choose Q hQ using ih
    have pos : 0 < (R.card:ℝ) := by exact_mod_cast card_pos.mpr hr
    have gh (z w) := (ts z).bounds.2.1 w
    have mass (w z) : 0 ≤ G z w + hit z w := add_nonneg (gh _ _) (hit_nonneg _ _)
    refine ⟨flow x R G Q,?_,?_,?_,?_,?_,extendRoutes R G Q hr arc ts hQ⟩
    · intro w y
      unfold flow
      split
      · exact le_rfl
      refine div_nonneg (sum_nonneg fun z _ => ?_) pos.le
      unfold send
      split
      · exact gh _ _
      exact (hQ z).nn _ _
    · simp [flow]
    · intro w
      have zero (z) : send G Q z w w = 0 := by
        by_cases d : z = w
        · subst z; simp [send,(ts w).bounds.1]
        simp [send,d,(hQ z).diag]
      simp [flow,zero]
    · intro w y
      by_cases d : w = x
      · simp [flow,d,grow]
      simp only [flow,grow,if_neg d,div_mul_eq_mul_div,sum_mul]
      refine div_le_div_of_nonneg_right (sum_le_sum fun z hz => ?_) pos.le
      by_cases h : z = w
      · subst z
        simpa [send, hit,(ts w).bounds.1] using (ts w).bounds.2.2 y
      simpa [send, hit,h] using (hQ z).cap w y
    · intro w
      by_cases d : w = x
      · simp [energy,grow,flow,d]
      let b z := (G z w + hit z w) * Real.sqrt e
      have bd (z) (_ : z ∈ R) : ∑ y, send G Q z w y ^ 2 ≤ (b z)^2 := by
        unfold b
        rw [mul_pow,Real.sq_sqrt he.le]
        by_cases h : z = w
        · subst z
          simpa [send,hit,(ts w).bounds.1,energy] using (small w).le
        simpa [send,hit,h,energy] using (hQ z).total w
      have tr := l2sum R univ (fun z => send G Q z w) b
        (fun z _ => mul_nonneg (mass w z) (Real.sqrt_nonneg _)) bd
      simp only [energy, flow, grow, if_neg d, div_pow, ← dsum, div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      unfold b at tr
      rw [← sum_mul,mul_pow,Real.sq_sqrt he.le] at tr
      exact tr

structure Table (D : V → V → Prop) (a e : ℝ) (x : V) (g c : V → ℝ) : Prop where
  nn : ∀ y, 0 ≤ c y
  link : ∀ y, 0 < g y → Link D x y (c y)
  single : ∀ y, g y ^ 2 * c y ≤ a^2*e
  total : (∑ y, g y ^ 2 * c y) ≤ e^2

theorem path_cost (ha : 0 < a) (he : 0 < e) (T : Tree D a e x g)
    (hs : energy g ≤ e) : ∃ c, Table D a e x g c := by
  obtain ⟨q,hq⟩ := traffic_exists ha he T
  let u (y w) := q w y / g y
  have dom (y) : g y ^2 * energy (u y) ≤ ∑ w, q w y ^2 := by
    unfold energy u
    rw [mul_sum]
    apply sum_le_sum
    intro w _
    by_cases h : g y = 0
    · simp [h,sq_nonneg]
    field_simp
  refine ⟨fun y => energy (u y),fun _ => energy_nn _,?_,?_,?_⟩
  · intro y hy
    refine ⟨u y, fun w => div_nonneg (hq.nn w _) hy.le, by simp [u,hq.start],
      by simp [u,hq.diag], ?_,le_rfl⟩
    intro f hf r h
    simp only [u, div_mul_eq_mul_div, ← dsum] at h
    apply hq.route _ hy f hf
    rwa [div_lt_iff₀ hy,mul_comm r] at h
  · intro y
    calc
      _ ≤ ∑ w, q w y ^2 := dom y
      _ ≤ ∑ w, g w ^2 * a^2 := sum_le_sum fun w _ => by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (hq.nn _ _) (hq.cap _ _) _
      _ ≤ _ := by
        rw [← sum_mul,mul_comm (a^2)]
        exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
  · calc
      _ ≤ ∑ y, ∑ w, q w y ^ 2 := sum_le_sum fun y _ => dom y
      _ = ∑ w, energy (q w) := sum_comm
      _ ≤ ∑ w, g w ^2 * e := sum_le_sum fun w _ => hq.total w
      _ ≤ _ := by
        rw [← sum_mul,sq e]
        exact mul_le_mul_of_nonneg_right hs he.le

end

section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {D : V → V → Prop} {a e : ℝ} {x : V} {g : V → ℝ}

variable {k : ℕ}

lemma select_uniform (hk : 3 ≤ k) (v : ℕ → V)
    (h : ∀ i j : ℕ, i < j → j < k →
      v i ≠ v j ∧ Link D (v i) (v j) (1/(k:ℝ)^2)) : HasTT D k := by
  have val : Valid D (range k) v (fun _ => 1/(k:ℝ)^2) := by
    constructor
    · intro i hi j hj eq
      rcases lt_trichotomy i j with l|l|l
      · exact ((h i j l (mem_range.mp hj)).1 eq).elim
      · exact l
      exact ((h j i l (mem_range.mp hi)).1 eq.symm).elim
    intro p hp
    obtain ⟨⟨_,b⟩,d⟩ := pairs_mem.mp hp
    exact (h _ _ d (mem_range.mp b)).2
  refine select_small val (card_range _) hk (1/(k:ℝ)^2) (fun _ _ => le_rfl) ?_
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have n := pair_count (range k)
  rw [card_range] at n
  have eq' : 2 * (pairs (range k)).card + k = k*k := by
    rw [n, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k (by omega))]
  have eq : 2 * ((pairs (range k)).card:ℝ) + k = (k:ℝ)*k := by exact_mod_cast eq'
  rw [sum_const,nsmul_eq_mul]
  field_simp
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

def Balanced (a : ℝ) (G : V → V → ℝ) (R : Finset V) :=
  ∀ y ∈ R, 1 ≤ ∑ z ∈ R, (a-G z y)

lemma greedy [Nonempty V] (hk : 3 ≤ k) (G : V → V → ℝ)
    (self : ∀ w, G w w = 0) (cap : ∀ z y, G z y ≤ a)
    {b : ℝ} (hb : 0 ≤ b) (sep : b < a)
    (rich : ∀ z y, b < G z y → Link D z y (1/(k:ℝ)^2))
    (no : ¬ HasTT D k) (S : Finset V) (size : (k:ℝ) ≤ (a-b)*S.card) :
    ∃ R ⊆ S, R.Nonempty ∧ Balanced a G R := by
  by_contra! bad
  have aux (n : ℕ) (R : Finset V) (sub : R ⊆ S) (mass : (n:ℝ) ≤ (a-b)*R.card) :
      ∃ v : ℕ → V, (∀ i < n, v i ∈ R) ∧ ∀ i j, i < j → j < n → b < G (v i) (v j) := by
    induction n generalizing R with
    | zero => exact ⟨fun _ => Classical.arbitrary V, by simp⟩
    | succ n ih =>
      have ne : R.Nonempty := by
        by_contra hn
        rw [not_nonempty_iff_eq_empty.mp hn] at mass
        simp at mass
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have fail := bad R sub ne
      unfold Balanced at fail
      push_neg at fail
      obtain ⟨y,hy,lt⟩ := fail
      let R' := R.filter (fun z => b < G z y)
      have sub' : R' ⊆ R := filter_subset _ _
      have d : ((R \ R').card:ℝ)*(a-b) < 1 := calc
        _ = ∑ _z ∈ R \ R', (a-b) := by rw [sum_const,nsmul_eq_mul]
        _ ≤ ∑ z ∈ R \ R', (a-G z y) := sum_le_sum fun z hz => by
          obtain ⟨m,t⟩ := mem_sdiff.mp hz
          exact sub_le_sub_left (le_of_not_gt (fun f => t (mem_filter.mpr ⟨m,f⟩))) a
        _ ≤ ∑ z ∈ R, (a-G z y) := sum_le_sum_of_subset_of_nonneg sdiff_subset
          (fun z _ _ => sub_nonneg.mpr (cap z y))
        _ < _ := lt
      have mass' : (n:ℝ) ≤ (a-b)*R'.card := by
        rw [card_sdiff sub',Nat.cast_sub (card_le_card sub')] at d
        push_cast at mass
        linarith
      obtain ⟨v,hv,hg⟩ := ih R' (sub'.trans sub) mass'
      refine ⟨fun i => if i = n then y else v i,?_,?_⟩
      · intro i hi
        dsimp only
        split
        · exact hy
        exact sub' (hv i (by omega))
      · intro i j ij jn
        dsimp only
        rw [if_neg (show i ≠ n by omega)]
        by_cases eq : j = n
        · rw [if_pos eq]
          exact (mem_filter.mp (hv i (by omega))).2
        rw [if_neg eq]
        exact hg _ _ ij (by omega)
  obtain ⟨v,_,hg⟩ := aux k S (Subset.rfl) size
  apply no
  apply select_uniform hk v
  intro i j ij jk
  have high := hg i j ij jk
  refine ⟨?_,rich _ _ high⟩
  intro eq
  rw [eq,self] at high
  exact not_lt_of_ge hb high

end

section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {D : V → V → Prop} {a e : ℝ} {x : V} {g : V → ℝ}

variable {k d : ℕ} [Nonempty V]

lemma balanced_cap {G : V → V → ℝ} {R : Finset V}
    (hb : Balanced a G R) (hr : R.Nonempty) (cap : ∀ z y, G z y ≤ a)
    (x : V) (ha : 0 < a) (y : V) : grow x R G y ≤ a := by
  unfold grow
  split
  · exact ha.le
  have pos : 0 < (R.card:ℝ) := by exact_mod_cast card_pos.mpr hr
  rw [div_le_iff₀ pos,sum_add_distrib]
  unfold hit
  rw [sum_ite_eq']
  split
  next hy =>
    have h := hb y hy
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at h
    linarith
  next hy =>
    rw [add_zero]
    simpa [mul_comm] using sum_le_sum (s := R) (fun z _ => cap z y)

lemma step_growth (R : Finset V) (G : V → V → ℝ)
    (hr : R.Nonempty) (no : x ∉ R) (cap : ∀ z y, G z y ≤ a)
    {b : ℝ} (old : ∀ z, b ≤ ∑ y, G z y) :
    b + (1-a) ≤ ∑ y, grow x R G y := by
  have pos : 0 < (R.card:ℝ) := by exact_mod_cast card_pos.mpr hr
  apply le_of_mul_le_mul_right _ pos
  rw [sum_mul]
  have eq : (∑ y, grow x R G y * R.card) =
      ∑ y ∈ univ.erase x, grow x R G y * R.card := by
    rw [← sum_erase_add _ (fun y => grow x R G y * R.card) (mem_univ x)]
    simp [grow]
  rw [eq]
  have ee := sum_congr (s₁ := univ.erase x) rfl
    (fun y hy => grow_mul R G hr (mem_erase.mp hy).1)
  rw [ee,sum_comm]
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun z hz => ?_
  have add := sum_erase_add univ (fun y => G z y + hit z y) (mem_univ x)
  have n : z ≠ x := by rintro rfl; contradiction
  rw [sum_add_distrib (s := univ)] at add
  simp only [show (∑ y, hit z y) = 1 by simp [hit], show hit z x = 0 by simp [hit,n]] at add
  linarith [old z,cap z x]

lemma one_step (irr : ∀ z, ¬ D z z) (hk : 3 ≤ k) (deg : MinOut D d)
    (no : ¬ HasTT D k) (ha : 0 < a) (he : 0 < e)
    (cond : (k:ℝ) ≤ a*(1-k*Real.sqrt e)*d)
    (G : V → V → ℝ) (ts : ∀ z, Tree D a e z (G z))
    (small : ∀ z, energy (G z) < e)
    {b : ℝ} (old : ∀ z, b ≤ ∑ y, G z y) (x : V) :
    ∃ g, Tree D a e x g ∧ b+(1-a) ≤ ∑ y, g y := by
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let t := (k:ℝ)*a*Real.sqrt e
  have cond' : (k:ℝ) ≤ (a-t)*d := by unfold t; linarith
  have sep : t < a := by
    by_contra! h
    exact (not_le_of_gt kp) (cond'.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
  have tn : 0 ≤ t := by unfold t; positivity
  have rich (z y) (h : t < G z y) : Link D z y (1/(k:ℝ)^2) := by
    obtain ⟨c,hc⟩ := path_cost ha he (ts z) (small z).le
    have gy := tn.trans_lt h
    obtain ⟨u,hu,hx,hy,ho,ce⟩ := hc.link y gy
    refine ⟨u,hu,hx,hy,ho,ce.trans ?_⟩
    rw [le_div_iff₀ (by positivity)]
    have hh : t^2 = (k:ℝ)^2 * (a^2*e) := by
      unfold t
      rw [mul_pow, mul_pow,Real.sq_sqrt he.le]
      ring
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (G z y)^2)
    nlinarith only [mul_le_mul_of_nonneg_right (hc.single y) (sq_nonneg (k:ℝ)),
      pow_le_pow_left₀ tn h.le 2,hh]
  obtain ⟨f,hf,hout⟩ := deg x
  let S := univ.image f
  have ca : S.card = d := by simp [S,card_image_of_injective _ hf]
  have cap := fun z => (ts z).bounds.2.2
  obtain ⟨R,sub,hr,hb⟩ := greedy hk G (fun z => (ts z).bounds.1) cap tn sep rich no S
    (by rw [ca]; exact cond')
  have arc (z) (hz : z ∈ R) : D x z := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp (sub hz)
    exact hout _
  have nx : x ∉ R := fun h => irr x (arc x h)
  exact ⟨_,Tree.node x R G hr arc nx ts small (balanced_cap hb hr cap x ha),
    step_growth R G hr nx cap old⟩

theorem tree_lemma (irr : ∀ z, ¬ D z z) (hk : 3 ≤ k) (deg : MinOut D d)
    (ha : 0 < a) (ha1 : a < 1) (he : 0 < e)
    (cond : (k:ℝ) ≤ a*(1-k*Real.sqrt e)*d) :
    HasTT D k ∨ ∃ x g, Tree D a e x g ∧ e ≤ energy g := by
  by_cases h : HasTT D k
  · exact .inl h
  right
  by_contra! low
  have stages (n : ℕ) : ∀ x, ∃ g, Tree D a e x g ∧ (n:ℝ)*(1-a) ≤ ∑ y, g y := by
    induction n with
    | zero => exact fun x => ⟨_,Tree.leaf x ha,by simp⟩
    | succ n ih =>
      choose G hG using ih
      intro x
      rw [Nat.cast_succ,add_mul,one_mul]
      exact one_step irr hk deg h ha he cond G (fun z => (hG z).1)
        (fun z => low z _ (hG z).1) (fun z => (hG z).2) x
  obtain ⟨n,hn⟩ := exists_nat_gt ((Fintype.card V:ℝ)*a/(1-a))
  obtain ⟨g,t,le⟩ := stages n (Classical.arbitrary V)
  have bound := sum_le_sum (s := univ) (fun y _ => t.bounds.2.2 y)
  rw [sum_const,nsmul_eq_mul,card_univ] at bound
  exact (not_le_of_gt ((div_lt_iff₀ (by linarith : 0 < 1-a)).mp hn)) (le.trans bound)

end

/-! ## 4. Proof of Theorem 1.2 -/

section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {D : V → V → Prop} {a e : ℝ} {x : V} {g : V → ℝ}

def pot (w g : V → ℝ) := ∑ y, w y * g y ^ 2

lemma visit_sq (x : V) (R : Finset V) (G : V → V → ℝ)
    (hr : R.Nonempty) (ha : 0 < a) (cap : ∀ y, grow x R G y ≤ a)
    (y : V) : grow x R G y ^2 * R.card ≤
      ∑ z ∈ R, ((G z y)^2 + 2*a*hit z y) := by
  let u := grow x R G y
  by_cases ne : y = x
  · rw [show grow x R G y = 0 by simp [grow,ne], zero_pow (by decide : 2 ≠ 0), zero_mul]
    exact sum_nonneg fun z _ => add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (hit_nonneg _ _))
  calc
    _ = ∑ z ∈ R, ((2*u)*(G z y + hit z y) - u^2) := by
      rw [sum_sub_distrib, ← mul_sum, ← grow_mul R G hr ne,sum_const,nsmul_eq_mul]
      unfold u
      ring
    _ ≤ _ := sum_le_sum fun z _ => by
      have hu : u ≤ a := cap y
      nlinarith only [mul_le_mul_of_nonneg_right hu (hit_nonneg z y), sq_nonneg (G z y-u)]

lemma next_choice (x : V) (R : Finset V) (G : V → V → ℝ)
    (hr : R.Nonempty) (ha : 0 < a) (cap : ∀ y, grow x R G y ≤ a)
    (w : V → ℝ) (hw : ∀ y, 0 ≤ w y) :
    ∃ z ∈ R, pot w (grow x R G) ≤ pot w (G z) + 2*a*w z := by
  by_contra! h
  have hs := sum_lt_sum_of_nonempty hr h
  rw [sum_const,nsmul_eq_mul,mul_comm (R.card:ℝ)] at hs
  apply (not_le_of_gt hs)
  unfold pot
  rw [sum_mul]
  calc
    _ ≤ ∑ y, ∑ z ∈ R, w y * (G z y ^ 2 + 2*a*hit z y) := by
      apply sum_le_sum
      intro y _
      rw [← mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (visit_sq x R G hr ha cap y) (hw y)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      simp only [mul_add, sum_add_distrib]
      congr 1
      simp [hit, mul_ite, mul_comm]

def after (z : V) (w c : V → ℝ) (l : ℝ) (y : V) :=
  if y = z then 0 else max 0 (w y-l*c y)

lemma debit {z : V} {w c : V → ℝ} {l b : ℝ}
    (hl : 0 < l) (tb : Table D a e z g c) (self : g z = 0)
    (eq : l*e^2 ≤ 2*a*(1-b)) :
    pot w g ≤ pot (after z w c l) g + 2*a*(1-b) := by
  have pt (y) : w y*g y^2 ≤ after z w c l y*g y^2 + l*(g y^2*c y) := by
    by_cases hy : y = z
    · simp [hy,self]
    simp only [after, if_neg hy]
    have cmp := mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) (w y-l*c y)) (sq_nonneg (g y))
    linarith
  unfold pot
  refine (sum_le_sum (s := univ) (fun y _ => pt y)).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left tb.total hl.le).trans eq)

lemma lift_visit {R : Finset V} {G : V → V → ℝ}
    (ts : ∀ z, Tree D a e z (G z)) {z : V} (hz : z ∈ R)
    {y : V} (hv : y = z ∨ 0 < G z y) : y = x ∨ 0 < grow x R G y := by
  by_cases h : y = x
  · exact .inl h
  right
  rw [grow, if_neg h]
  have nn (v) : 0 ≤ G v y := (ts v).bounds.2.1 _
  refine div_pos ?_ (by exact_mod_cast card_pos.mpr (show R.Nonempty from ⟨z,hz⟩))
  refine lt_of_lt_of_le ?_ (single_le_sum (s := R) (f := fun t => G t y + hit t y)
    (fun t _ => add_nonneg (nn t) (hit_nonneg _ _)) hz)
  rcases hv with eq|pos
  · simp only [hit,if_pos eq.symm]
    linarith [nn z]
  exact add_pos_of_pos_of_nonneg pos (hit_nonneg _ _)

lemma prepend {J : Finset ℕ} {v : ℕ → V} {c : ℕ × ℕ → ℝ}
    (n : ℕ) (z : V) (u : V → ℝ) (good : Valid D J v c)
    (ord : ∀ i ∈ J, n < i) (new : ∀ i ∈ J, z ≠ v i)
    (bridge : ∀ i ∈ J, Link D z (v i) (u (v i))) :
    ∃ C, Valid D (insert n J) (fun i => if i = n then z else v i) C ∧
      ∑ p ∈ pairs (insert n J), C p =
        (∑ p ∈ pairs J, c p) + ∑ i ∈ J, u (v i) := by
  let C (p : ℕ × ℕ) := if p.1 = n then u (v p.2) else c p
  have diff (i) (hi : i ∈ J) := (ord i hi).ne'
  have eq : pairs (insert n J) = pairs J ∪ J.image (fun i => (n,i)) := by
    ext ⟨i,j⟩
    simp only [pairs_mem,mem_insert,mem_union,mem_image,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl|hi,rfl|hj⟩,lt⟩
      · exact (lt_irrefl _ lt).elim
      · exact .inr ⟨_,hj,rfl,rfl⟩
      · exact (not_lt_of_ge (ord i hi).le lt).elim
      · exact .inl ⟨⟨hi,hj⟩,lt⟩
    · rintro (⟨⟨hi,hj⟩,lt⟩|⟨j,hj,rfl,rfl⟩)
      · exact ⟨⟨.inr hi,.inr hj⟩,lt⟩
      · exact ⟨⟨.inl rfl,.inr hj⟩,ord _ hj⟩
  have dis : Disjoint (pairs J) (J.image (fun i => (n,i))) := by
    refine disjoint_left.mpr ?_
    intro p hp hq
    obtain ⟨i,hi,eq'⟩ := mem_image.mp hq
    subst p
    exact lt_irrefl _ (ord _ (pairs_mem.mp hp).1.1)
  refine ⟨C,⟨?_,?_⟩,?_⟩
  · intro i hi j hj
    change i ∈ insert n J at hi
    change j ∈ insert n J at hj
    dsimp only
    rcases mem_insert.mp hi with h|h <;> rcases mem_insert.mp hj with t|t
    · exact fun _ => h.trans t.symm
    · simp [h,diff j t,new j t]
    · simp [t,diff i h,(new i h).symm]
    · simp only [if_neg (diff i h),if_neg (diff j t)]
      exact good.1 h t
  · rw [eq]
    intro p hp
    rcases mem_union.mp hp with h|h
    · obtain ⟨⟨hi,hj⟩,_⟩ := pairs_mem.mp h
      simpa only [C,if_neg (diff _ hi),if_neg (diff _ hj)] using good.2 p h
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      simpa [C,diff j hj] using bridge _ hj
  · rw [eq,sum_union dis,sum_image (by intro i _ j _ hij; exact (Prod.mk.inj hij).2)]
    congr 1
    · exact sum_congr rfl fun p hp => if_neg (diff _ (pairs_mem.mp hp).1.1)
    · simp [C]

end

section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {D : V → V → Prop} {a e : ℝ} {x : V} {g : V → ℝ}

theorem descent {l b : ℝ} (ha : 0 < a) (he : 0 < e) (hl : 0 < l)
    (fee : l*e^2 ≤ 2*a*(1-b)) (t : Tree D a e x g)
    (n : ℕ) (w : V → ℝ) (hw : ∀ y, 0 ≤ w y) :
    ∃ (J : Finset ℕ) (v : ℕ → V) (c : ℕ × ℕ → ℝ), Valid D J v c ∧
      (∀ i ∈ J, n ≤ i ∧ 0 < w (v i) ∧ (v i = x ∨ 0 < g (v i))) ∧
      pot w g ≤ 2*a*((∑ i ∈ J, (1-b+w (v i))) - l*∑ p ∈ pairs J, c p) := by
  induction t generalizing n w with
  | leaf x hp =>
    refine ⟨∅,fun _ => x,fun _ => 0,⟨?_,?_⟩,?_,?_⟩ <;> simp [pairs,pot]
  | node x R G hr arc no ts small cap ih =>
    obtain ⟨z,hz,best⟩ := next_choice x R G hr ha cap w hw
    by_cases active : 0 < w z
    · obtain ⟨u,table⟩ := path_cost ha he (ts z) (small z).le
      let w' := after z w u l
      have nn (y) : 0 ≤ w' y := by
        unfold w' after
        split
        · exact le_rfl
        exact le_max_left _ _
      obtain ⟨J,v,c,valid,range',score⟩ := ih z (n+1) w' nn
      have ord (i) (hi : i ∈ J) : n < i := (range' i hi).1
      have diff (i) (hi : i ∈ J) : z ≠ v i := by
        intro eq
        have h := (range' i hi).2.1
        simp [w',after,← eq] at h
      have fre (i) (hi : i ∈ J) : 0 < G z (v i) :=
        (range' i hi).2.2.resolve_left (diff i hi).symm
      obtain ⟨C,val,cs⟩ := prepend n z u valid ord diff
        (fun i hi => table.link _ (fre i hi))
      have lower (i) (hi : i ∈ J) : 0 < w (v i) - l*u (v i) := by
        have h := (range' i hi).2.1
        simpa [w',after,(diff i hi).symm] using h
      have gain := debit (w := w) hl table (ts z).bounds.1 fee
      have miss : n ∉ J := fun h => lt_irrefl n (ord n h)
      refine ⟨insert n J,_,C,val,?_,?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl|m
        · rw [if_pos rfl]
          exact ⟨le_rfl,active,lift_visit ts hz (.inl rfl)⟩
        rw [if_neg (ord i m).ne']
        exact ⟨(ord i m).le, by linarith [lower i m, mul_nonneg hl.le (table.nn (v i))],
          lift_visit ts hz (.inr (fre i m))⟩
      · have ew : ∑ i ∈ J, (1-b+w' (v i)) =
            (∑ i ∈ J, (1-b+w (v i))) - l*∑ i ∈ J, u (v i) := by
          rw [mul_sum,← sum_sub_distrib]
          refine sum_congr rfl fun i hi => ?_
          simp only [w',after,if_neg (diff i hi).symm,max_eq_right (lower i hi).le]
          ring
        rw [ew] at score
        rw [cs,sum_insert miss]
        simp only [if_true]
        have sw : (∑ i ∈ J, (1-b+w (if i = n then z else v i))) =
            ∑ i ∈ J, (1-b+w (v i)) :=
          sum_congr rfl fun i hi => by rw [if_neg (ord i hi).ne']
        rw [sw]
        change pot w (G z) ≤ pot w' (G z) + _ at gain
        linarith only [best,gain,score]
    · obtain ⟨J,v,c,valid,range',score⟩ := ih z n w hw
      have zero := le_antisymm (le_of_not_gt active) (hw z)
      rw [zero,mul_zero,add_zero] at best
      refine ⟨J,v,c,valid,?_,best.trans score⟩
      exact fun i hi => ⟨(range' i hi).1,(range' i hi).2.1,
        lift_visit ts hz (range' i hi).2.2⟩

theorem finish {k : ℕ} (hk : 3 ≤ k) {b : ℝ} (hb : 0 ≤ b)
    (ha : 0 < a) (he : 0 < e)
    (init : 2*a*k ≤ b*e)
    (fee : (9*(k:ℝ)/8)*e^2 ≤ 2*a*(1-b))
    (T : Tree D a e x g) (large : e ≤ energy g) : HasTT D k := by
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨J,v,c,valid,_,score⟩ :=
    descent ha he (by positivity : 0 < 9*(k:ℝ)/8) fee T 0 (fun _ => b) (fun _ => hb)
  have total : pot (fun _ => b) g = b * energy g := by simp [pot,energy,mul_sum]
  simp only [total,sub_add_cancel, sum_const,nsmul_eq_mul,mul_one] at score
  have h := (init.trans (mul_le_mul_of_nonneg_left large hb)).trans score
  have key := le_of_mul_le_mul_left h (show 0 < 2*a by positivity)
  exact select_total hk valid (by linarith only [key])

end

section

variable {V : Type}

section Parameters

def alpha (k : ℕ) : ℝ := 49/(750*(k:ℝ)^3)
def eta (k : ℕ) : ℝ := 14/(75*(k:ℝ)^2)

lemma parameters (k : ℕ) (hk : 3 ≤ k) :
    0 < alpha k ∧ alpha k < 1 ∧ 0 < eta k ∧
    (k:ℝ) ≤ alpha k * (1-k*Real.sqrt (eta k)) * ((27*k^4 : ℕ):ℝ) ∧
    2*alpha k*k = (7/10)*eta k ∧
    (9*(k:ℝ)/8)*eta k^2 = 2*alpha k*(1-7/10) := by
  have k3 : (3:ℝ) ≤ k := by exact_mod_cast hk
  have kp : (0:ℝ) < k := by linarith
  have ep : 0 < eta k := by unfold eta; positivity
  have ap : 0 < alpha k := by unfold alpha; positivity
  refine ⟨ap,?_,ep,?_,?_,?_⟩
  · unfold alpha
    rw [div_lt_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) k3 3]
  · have he : ((k:ℝ)*Real.sqrt (eta k))^2 = 14/75 := by
      rw [mul_pow, Real.sq_sqrt ep.le]
      unfold eta
      field_simp
      ring
    have hh : (k:ℝ)*Real.sqrt (eta k) ≤ 191/441 := by nlinarith
    push_cast
    calc
      _ = alpha k * (1-191/441) * (27*(k:ℝ)^4) := by
        unfold alpha
        field_simp
        ring
      _ ≤ _ := by gcongr
  · unfold eta alpha
    field_simp
    ring
  · unfold eta alpha
    field_simp
    ring
end Parameters

lemma two {D : V → V → Prop} {x y : V} (ne : x ≠ y) (arc : D x y) : HasTT D 2 := by
  let b (i : Fin 2) := if i = 0 then x else y
  refine ⟨b,fun _ => [],?_,?_,by simp⟩
  · intro i j h
    dsimp [b] at h
    split at h <;> split at h
    · omega
    · exact (ne h).elim
    · exact (ne h.symm).elim
    · omega
  · intro i j lt
    have hi : i = 0 := by omega
    have hj : j ≠ 0 := by omega
    simp [b,hi,hj,Follows,arc,ne]

theorem main {V : Type} [Fintype V] [Nonempty V] (D : V → V → Prop)
    (irr : ∀ x, ¬D x x) (k : ℕ) (hk : 0 < k) (deg : MinOut D (27*k^4)) :
    HasTT D k := by
  classical
  by_cases h1 : k = 1
  · subst k
    refine ⟨fun _ => Classical.arbitrary V,fun _ => [],?_,?_,?_⟩
    · exact fun i j _ => Fin.ext (by omega)
    · intro i j h; omega
    · intro i j p q h; omega
  by_cases h2 : k = 2
  · subst k
    let x := Classical.arbitrary V
    obtain ⟨f,_,h⟩ := deg x
    let i : Fin (27*2^4) := ⟨0,by decide⟩
    exact two (x := x) (y := f i) (fun eq => irr x (eq.symm ▸ h i)) (h i)
  have h : 3 ≤ k := by omega
  obtain ⟨ap,al,ep,condition,init,fee⟩ := parameters k h
  rcases tree_lemma irr h deg ap al ep condition with done|⟨x,g,t,large⟩
  · exact done
  exact finish h (by norm_num : (0:ℝ) ≤ 7/10) ap ep init.le fee.le t large

theorem conjecture (k : ℕ) (hk : 0 < k) :
    ∃ d : ℕ, ∀ (W : Type) [Fintype W] [Nonempty W] (D : W → W → Prop),
      (∀ x, ¬D x x) → MinOut D d → HasTT D k :=
  ⟨27*k^4, fun _ _ _ D h deg => main D h k hk deg⟩

end

section

variable {V : Type} [Fintype V] [DecidableEq V]

variable {U : Type} [Fintype U]

def Subdivision (F : U → U → Prop) (D : V → V → Prop) : Prop :=
  ∃ (b : U → V) (L : U × U → List V),
    Function.Injective b ∧
    (∀ i j, F i j → Follows D (b i) (b j) (L (i,j)) ∧
      (b i :: (L (i,j) ++ [b j])).Nodup ∧ ∀ t, b t ∉ L (i,j)) ∧
    ∀ i j p q, F i j → F p q → (i,j) ≠ (p,q) →
      ∀ w, w ∈ L (i,j) → w ∉ L (p,q)

def Acyclic (F : U → U → Prop) : Prop := ∀ x, ¬Relation.TransGen F x x

theorem topological (F : U → U → Prop) (acy : Acyclic F) :
    ∃ r : U → Fin (Fintype.card U), Function.Injective r ∧
      ∀ x y, F x y → r x < r y := by
  classical
  let pred (x : U) := univ.filter fun i => Relation.TransGen F i x
  have inc (x y : U) (e : F x y) : (pred x).card < (pred y).card := by
    apply card_lt_card
    constructor
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans (.single e)⟩
    · intro h
      exact acy x (mem_filter.mp (h (show x ∈ pred y from
        mem_filter.mpr ⟨mem_univ _, .single e⟩))).2
  let f := Fintype.equivFin U
  let key (x : U) := (pred x).card * Fintype.card U + (f x).val
  have cmp (x y : U) (h : (pred x).card < (pred y).card) : key x < key y := by
    have h' := Nat.mul_le_mul_right (Fintype.card U) (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at h'
    have := (f x).isLt
    unfold key
    omega
  have inj : Function.Injective key := by
    intro x y he
    rcases lt_trichotomy (pred x).card (pred y).card with h|h|h
    · exact (ne_of_lt (cmp x y h) he).elim
    · apply f.injective
      apply Fin.ext
      unfold key at he
      rw [h] at he
      exact Nat.add_left_cancel he
    · exact (ne_of_lt (cmp y x h) he.symm).elim
  let below (x : U) := univ.filter fun i => key i < key x
  have small (x : U) : (below x).card < Fintype.card U := by
    rw [← card_univ]
    apply card_lt_card
    exact ⟨subset_univ _, fun h => lt_irrefl _ (mem_filter.mp (h (mem_univ x))).2⟩
  let r (x : U) : Fin (Fintype.card U) := ⟨_, small x⟩
  have mono (x y : U) (h : key x < key y) : r x < r y := by
    change (below x).card < (below y).card
    apply card_lt_card
    exact ⟨fun i hi => mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp hi).2 h⟩,
      fun s => lt_irrefl _ (mem_filter.mp (s (show x ∈ below y from
        mem_filter.mpr ⟨mem_univ _,h⟩))).2⟩
  refine ⟨r, ?_, fun x y h => mono x y (cmp x y (inc x y h))⟩
  intro x y e
  rcases lt_trichotomy (key x) (key y) with h|h|h
  · exact (ne_of_lt (mono x y h) e).elim
  · exact inj h
  · exact (ne_of_lt (mono y x h) e.symm).elim

theorem acyclic_corollary [Nonempty U] {W : Type} [Fintype W] [Nonempty W]
    (F : U → U → Prop) (acy : Acyclic F) (D : W → W → Prop)
    (irr : ∀ x, ¬D x x) (deg : MinOut D (27 * (Fintype.card U)^4)) :
    Subdivision F D := by
  obtain ⟨r,ri,ord⟩ := topological F acy
  obtain ⟨b,L,bi,h,dis⟩ := main D irr _ Fintype.card_pos deg
  refine ⟨b ∘ r, fun p => L (r p.1,r p.2), bi.comp ri, ?_, ?_⟩
  · intro i j e
    obtain ⟨a,t,s⟩ := h _ _ (ord i j e)
    exact ⟨a,t,fun v => s (r v)⟩
  · intro i j p q e a ne
    refine dis _ _ _ _ (ord i j e) (ord p q a) ?_
    intro eq
    exact ne (Prod.ext (ri (Prod.mk.inj eq).1) (ri (Prod.mk.inj eq).2))

end

/-! ## 5. Concluding remarks -/

section

variable {V : Type} [Fintype V] [DecidableEq V]

def bipartite (d : ℕ) (x y : Bool × Fin d) : Prop := x.1 ≠ y.1

def lowerBound (k : ℕ) := ((k+1)/2).choose 2 + k/2

theorem bip_out (d : ℕ) : MinOut (bipartite d) d := by
  intro x
  refine ⟨fun i => (!x.1,i),fun _ _ e => (Prod.mk.inj e).2, ?_⟩
  intro i
  change x.1 ≠ !x.1
  cases x.1 <;> decide

theorem bip_exact (d : ℕ) (hd : 0 < d) : ¬ MinOut (bipartite d) (d+1) := by
  intro bad
  obtain ⟨f,fi,arc⟩ := bad (true,⟨0,hd⟩)
  have inj : Function.Injective (fun i => (f i).2) := by
    intro i j he
    apply fi
    refine Prod.ext ?_ he
    have hi : true ≠ (f i).1 := arc i
    have hj : true ≠ (f j).1 := arc j
    cases a : (f i).1 <;> cases b : (f j).1 <;> simp_all
  have := Fintype.card_le_of_injective _ inj
  simp at this

private lemma count_fin_pairs {k : ℕ} (J : Finset (Fin k)) :
    2 * ((J ×ˢ J).filter fun p => p.1 < p.2).card = J.card*J.card-J.card := by
  have he : ((J ×ˢ J).filter fun p => p.1 < p.2).card =
      (pairs (J.image Fin.val)).card := by
    apply card_bij (fun p _ => (p.1.val,p.2.val))
    · rintro ⟨i,j⟩ h
      obtain ⟨a,b⟩ := mem_filter.mp h
      obtain ⟨hi,hj⟩ := mem_product.mp a
      exact pairs_mem.mpr ⟨⟨mem_image_of_mem _ hi,mem_image_of_mem _ hj⟩,b⟩
    · intro p _ q _ e
      exact Prod.ext (Fin.ext (Prod.mk.inj e).1) (Fin.ext (Prod.mk.inj e).2)
    · rintro ⟨i,j⟩ h
      obtain ⟨⟨a,b⟩,lt⟩ := pairs_mem.mp h
      obtain ⟨x,hx,ex⟩ := mem_image.mp a
      obtain ⟨y,hy,ey⟩ := mem_image.mp b
      change x.val = i at ex
      change y.val = j at ey
      subst i; subst j
      exact ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,lt⟩,rfl⟩
  rw [he,pair_count,card_image_of_injective J Fin.val_injective]

private lemma count_opposite {d k : ℕ} [NeZero d]
    (h : HasTT (bipartite d) k) :
    ∃ a : ℕ, (k+1)/2 ≤ a ∧ a.choose 2 + (k-a) ≤ d := by
  classical
  obtain ⟨b,L,bi,walk,dis⟩ := h
  let B (s : Bool) := univ.filter fun i => (b i).1 = s
  have ex : ∃ s, (k+1)/2 ≤ (B s).card := by
    by_cases h : (k+1)/2 ≤ (B true).card
    · exact ⟨true,h⟩
    have he : univ \ B true = B false := by
      ext i
      simp [B]
    have hcount := card_sdiff_add_card_eq_card (subset_univ (B true))
    rw [he,card_univ,Fintype.card_fin] at hcount
    exact ⟨false,by omega⟩
  obtain ⟨s,hs⟩ := ex
  let J := B s
  let O := univ \ J
  let P := (J ×ˢ J).filter fun p => p.1 < p.2
  have witness : ∀ p ∈ P, ∃ w ∈ L p, w.1 ≠ s := by
    rintro ⟨i,j⟩ hp
    obtain ⟨a,lt⟩ := mem_filter.mp hp
    obtain ⟨hi,hj⟩ := mem_product.mp a
    have ei : (b i).1 = s := (mem_filter.mp hi).2
    have ej : (b j).1 = s := (mem_filter.mp hj).2
    have f := (walk i j lt).1
    cases hl : L (i,j) with
    | nil => simp [hl,Follows,bipartite,ei,ej] at f
    | cons w l =>
      rw [hl] at f
      exact ⟨w,List.mem_cons_self,fun e => f.1 (ei.trans e.symm)⟩
  choose! W hw hw' using witness
  have inj : Set.InjOn W ↑P := by
    rintro ⟨i,j⟩ h ⟨p,q⟩ a e
    by_contra bad
    exact dis i j p q (mem_filter.mp h).2 (mem_filter.mp a).2 bad _ (hw _ h)
      (by rw [e]; exact hw _ a)
  have sep : Disjoint (P.image W) (O.image b) := by
    apply disjoint_left.mpr
    intro w h1 h2
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h1
    obtain ⟨i,_,e⟩ := mem_image.mp h2
    exact (walk _ _ (mem_filter.mp hp).2).2.2 i (e.symm ▸ hw p hp)
  let A := P.image W ∪ O.image b
  have opp : ∀ w ∈ A, w.1 ≠ s := by
    intro w hw0
    rcases mem_union.mp hw0 with h|h
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact hw' p hp
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact fun E => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,E⟩)
  have sub : A ⊆ univ.image (fun i : Fin d => (!s,i)) := by
    intro w h
    refine mem_image.mpr ⟨w.2,mem_univ _,Prod.ext ?_ rfl⟩
    have hn := opp w h
    change (!s) = w.1
    cases s <;> cases e : w.1 <;> simp_all only [Bool.not_false, Bool.not_true,
      ne_eq, not_true_eq_false, not_false_eq_true, Bool.false_eq_true, Bool.true_eq_false]
  have small := (card_le_card sub).trans card_image_le
  rw [card_univ,Fintype.card_fin] at small
  unfold A at small
  rw [card_union_of_disjoint sep,card_image_of_injOn inj,card_image_of_injective _ bi] at small
  have n : 2 * P.card = J.card * J.card - J.card := count_fin_pairs J
  have o : O.card = k - J.card := by
    unfold O
    rw [card_sdiff (subset_univ J),card_univ,Fintype.card_fin]
  refine ⟨J.card, hs, ?_⟩
  rw [Nat.choose_two_right,Nat.mul_sub,Nat.mul_one,← n,← o]
  omega

theorem lower_example (k : ℕ) (hk : 3 ≤ k) :
    let d := lowerBound k - 1
    0 < d ∧ (∀ x, ¬bipartite d x x) ∧ MinOut (bipartite d) d ∧
    ¬ MinOut (bipartite d) (d+1) ∧ ¬HasTT (bipartite d) k := by
  let t := (k+1)/2
  have ht : 2 ≤ t := by unfold t; omega
  have hct : 1 ≤ t.choose 2 := by
    rw [Nat.choose_two_right]
    have := Nat.mul_le_mul ht (show 1 ≤ t-1 by omega)
    omega
  let d := lowerBound k - 1
  have hd : 0 < d := by
    change 0 < t.choose 2 + k/2 - 1
    omega
  refine ⟨hd, fun x h => h rfl, bip_out d, bip_exact d hd, ?_⟩
  letI : NeZero d := ⟨hd.ne'⟩
  intro h
  obtain ⟨a,ha,b⟩ := count_opposite (d := d) h
  change t ≤ a at ha
  change a.choose 2 + (k-a) ≤ t.choose 2 + k/2 - 1 at b
  have he : (t:ℤ)*t + 3*a ≤ (a:ℤ)*a + 3*t := by
    nlinarith [mul_nonneg (show (0:ℤ) ≤ a-t by omega) (show (0:ℤ) ≤ a+t-3 by omega)]
  have he' : t*t + 3*a ≤ a*a + 3*t := by exact_mod_cast he
  have hh : t + k/2 = k := by unfold t; omega
  rw [Nat.choose_two_right,Nat.choose_two_right,Nat.mul_sub,Nat.mul_sub,
    Nat.mul_one,Nat.mul_one] at b
  have := Nat.mul_le_mul_right t ht
  omega

theorem lower_forces (k f : ℕ) (hk : 3 ≤ k)
    (hf : ∀ (W : Type) [Fintype W] [Nonempty W] (D : W → W → Prop),
      (∀ x, ¬D x x) → MinOut D f → HasTT D k) : lowerBound k ≤ f := by
  by_contra! h
  let d := lowerBound k - 1
  obtain ⟨hd,irr,deg,_,no⟩ := lower_example k hk
  letI : NeZero d := ⟨(show 0 < d from hd).ne'⟩
  apply no
  apply hf (Bool × Fin d) (bipartite d) irr
  intro x
  obtain ⟨g,gi,arc⟩ := deg x
  let inc (i : Fin f) : Fin d := ⟨i.val, by unfold d; omega⟩
  exact ⟨g ∘ inc, fun i j e => Fin.ext (congrArg (fun i : Fin d => i.val) (gi e)),fun i => arc (inc i)⟩

def QuadraticQuestion : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ (k : ℕ), 0 < k →
    ∀ (W : Type) [Fintype W] [Nonempty W] (D : W → W → Prop),
    (∀ x, ¬D x x) → MinOut D (C*k^2) → HasTT D k

end

end Mader

end
