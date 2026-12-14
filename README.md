# Mader's subdivision conjecture

[![Lean](https://github.com/shuowei30/Mader-Subdivision-Conjecture/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/shuowei30/Mader-Subdivision-Conjecture/actions/workflows/lean.yml)

This repository formalizes the following bound in Lean 4.

**Theorem 1.2.** Let $k$ be a positive integer. Every finite nonempty loopless digraph $D$ with $\delta^+(D) \geq 27k^4$ contains a subdivision of the transitive tournament on $k$ vertices.

In [`Mader.main`](Mader.lean#L1755-L1775), [`MinOut D d`](Mader.lean#L45-L46) means that each vertex has at least $d$ distinct out-neighbors.
The conclusion [`HasTT D k`](Mader.lean#L37-L43) gives $k$ distinct branch vertices in order and a directed path from each earlier vertex to each later one.
The path interiors are pairwise disjoint and avoid all branch vertices.

## Proof

The five sections of [`Mader.lean`](Mader.lean) follow the paper.

1. [Introduction](Mader.lean#L27)
2. [Choosing internally disjoint paths](Mader.lean#L50)
3. [Trees of directed walks](Mader.lean#L747)
4. [Proof of Theorem 1.2](Mader.lean#L1476)
5. [Concluding remarks](Mader.lean#L1867)

## Build

The project uses [Lean 4.19.0](lean-toolchain). The [Lake manifest](lake-manifest.json) pins the exact Mathlib revision.
With Git and [elan](https://github.com/leanprover/elan) installed, run the following command from the repository root.

```sh
lake build
```

## Axioms

The [Lean workflow](.github/workflows/lean.yml) builds the project and checks the axioms used by `Mader.main`.
To inspect them locally after building, run the following commands in a Lean file in the project root.

```lean
import Mader
#print axioms Mader.main
```

```text
'Mader.main' depends on axioms: [propext, Classical.choice, Quot.sound]
```
