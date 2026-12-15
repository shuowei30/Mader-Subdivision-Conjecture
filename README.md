# Mader's subdivision conjecture

[![Lean](https://github.com/shuowei30/Mader-Subdivision-Conjecture/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/shuowei30/Mader-Subdivision-Conjecture/actions/workflows/lean.yml)

This repository contains the Lean 4 formalization of Theorem 1.2 in [*A Proof of Mader's Subdivision Conjecture*](https://arxiv.org/abs/2612.22664), by Yufei Chang, Yangyang Cheng, Zhilan Wang, and Shuo Wei.

**Theorem 1.2.** For every positive integer $k$, every finite nonempty loopless digraph with minimum outdegree at least $27k^4$ contains a subdivision of the transitive tournament on $k$ vertices. Opposite arcs are allowed in the host digraph.

The theorem is formalized as [`Mader.main`](https://github.com/shuowei30/Mader-Subdivision-Conjecture/blob/2c995c0/Mader.lean#L1667-L1687). The definitions of [`HasTT` and `MinOut`](https://github.com/shuowei30/Mader-Subdivision-Conjecture/blob/2c995c0/Mader.lean#L34-L43) specify the subdivision and the minimum outdegree condition. The subdivision paths have pairwise disjoint interiors and avoid all branch vertices internally.

The [GitHub Actions run for this commit](https://github.com/shuowei30/Mader-Subdivision-Conjecture/actions/runs/49294527424) built the project and checked the axiom dependencies of `Mader.main`.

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
