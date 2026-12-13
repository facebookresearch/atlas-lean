/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Sym.Sym2

@[expose] public section

open scoped BigOperators

namespace WantedExt.Probability.DimerPartitionFunctionWanted

/-- **Dimer configuration and partition function on a finite weighted graph.**
Let `G = (V, E)` be a finite simple graph with `|V| = 2 * n` for some `n ≥ 1`,
equipped with positive edge weights `wt : E → {r : ℝ // 0 < r}`.
A *dimer configuration* (perfect matching) of `G` is a subset `M ⊆ E` such that
every vertex is incident to exactly one edge in `M`; `configs` is the finite set
`ℳ(G)` of all of them, characterized by
`M ∈ configs ↔ ∀ v, ∃! e, e ∈ M ∧ v ∈ (e : Sym2 V)`.
The *dimer partition function* is `Z(G, wt) = ∑ M ∈ configs, ∏ e ∈ M, wt e`.

Source: P. W. Kasteleyn, *The statistics of dimers on a lattice: I. The number of
dimer arrangements on a quadratic lattice*, Physica 27 (1961), 1209–1225,
https://doi.org/10.1016/0031-8914%2861%2990063-5, Section 2.

Source: R. Kenyon, *Lectures on dimers*, in *Statistical Mechanics*,
IAS/Park City Math. Ser. 16, Amer. Math. Soc. (2009), 191–230,
https://doi.org/10.1090/pcms/016/04, Section 2. -/
public def_wanted dimerPartitionFunction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (n : ℕ) (hn : 1 ≤ n)
    (hcard : Fintype.card V = 2 * n) (wt : G.edgeSet → { r : ℝ // 0 < r }) :
    Σ configs : Finset (Finset G.edgeSet),
      { Z : ℝ //
        (∀ M : Finset G.edgeSet, M ∈ configs ↔ ∀ v : V, ∃! e, e ∈ M ∧ v ∈ (e : Sym2 V)) ∧
        Z = ∑ M ∈ configs, ∏ e ∈ M, ↑(wt e) }

end WantedExt.Probability.DimerPartitionFunctionWanted
