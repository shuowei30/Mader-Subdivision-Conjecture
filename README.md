# Mader's subdivision conjecture

[![Lean](https://github.com/shuowei30/Mader-Subdivision-Conjecture/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/shuowei30/Mader-Subdivision-Conjecture/actions/workflows/lean.yml)

This repository formalizes Theorem 1.2 from [*A Proof of Mader's Subdivision Conjecture*](https://arxiv.org/abs/2612.22664) in Lean 4.

**Theorem 1.2.** Let $k$ be a positive integer. Every finite nonempty loopless digraph with minimum outdegree at least $27k^4$ contains a subdivision of the transitive tournament on $k$ vertices. Opposite arcs are allowed.

In [`Mader.main`](Mader.lean#L1755-L1775), [`MinOut D d`](Mader.lean#L45-L46) means that every vertex has at least $d$ distinct out-neighbors. The paths in [`HasTT D k`](Mader.lean#L37-L43) have pairwise disjoint interiors containing no branch vertices.

The same file also proves the [corollary for acyclic digraphs](Mader.lean#L1850) and the [quadratic lower bound](Mader.lean#L2017).

## Build

The project uses [Lean 4.19.0](lean-toolchain) and [Mathlib](lake-manifest.json).

```sh
lake exe cache get
lake build
```

The [Lean workflow](.github/workflows/lean.yml) builds the project and checks the axiom dependencies of `Mader.main`.
