/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Order.Lattice.Nat

/-!
# The first-order leaf depth metaconcept

The depth of a vertex of a rooted digraph, the least number of edges on a directed path from the
root to it (`leafDepth`), and the first-order leaf depth metaconcept of Fischer, Hamann and Wicke,
the sum over the leaves of a function of their depths (`leafDepthMetaconcept`). These keep the
names they had in `WantedExt.Biology.LeafDepthMetaconceptWanted`, which states their properties on
tree shapes and re-exports this module.

## References

* M. Fischer, T. N. Hamann and K. Wicke, "Metaconcepts of rooted tree balance", Bulletin of
  Mathematical Biology 87(9) (2025), 134, Section 2.1, https://doi.org/10.1007/s11538-025-01509-y.
-/

@[expose] public section

namespace WantedExt.Biology.LeafDepthMetaconceptWanted

open scoped BigOperators NNReal

/-- The least number of edges in a directed path from the root to a vertex.
In a rooted tree, the root-to-vertex path exists and is unique. -/
noncomputable def leafDepth {V : Type*} (G : Digraph V) (r x : V) : ℕ :=
  sInf {d | ∃ p : List V, p ∈ G.paths ∧ p.head? = some r ∧
    p.getLast? = some x ∧ p.length = d + 1}

/-- **First-order leaf depth metaconcept.**
The first-order leaf depth metaconcept of `G` rooted at `r`: the sum, over all leaves `x` of
`G`, of `f` evaluated at the depth of `x` from `r` (`f : ℝ≥0 → ℝ`). -/
noncomputable def leafDepthMetaconcept {V : Type*} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (r : V) (f : ℝ≥0 → ℝ) : ℝ :=
  ∑ x ∈ G.leaves, f (leafDepth G r x : ℝ≥0)

end WantedExt.Biology.LeafDepthMetaconceptWanted
