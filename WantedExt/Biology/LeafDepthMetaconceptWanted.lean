/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Order.Lattice.Nat

/-! # Leaf depth metaconcept -/

@[expose] public section

namespace WantedExt.Biology.LeafDepthMetaconceptWanted

open scoped BigOperators NNReal

/-- The least number of edges in a directed path from the root to a vertex.
In a rooted tree, the root-to-vertex path exists and is unique. -/
noncomputable def leafDepth {V : Type*} (G : Digraph V) (r x : V) : ℕ :=
  sInf {d | ∃ p : List V, p ∈ G.paths ∧ p.head? = some r ∧
    p.getLast? = some x ∧ p.length = d + 1}

/-- The ascending list of all leaf depths, retaining repeated depths. -/
noncomputable def leafDepthSequence {V : Type*} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (r : V) : List ℕ :=
  (G.leaves.val.map (leafDepth G r)).sort (· ≤ ·)

/-- **First-order leaf depth metaconcept.**
The first-order leaf depth metaconcept of `G` rooted at `r`: the sum, over all leaves `x` of
`G`, of `f` evaluated at the depth of `x` from `r` (`f : ℝ≥0 → ℝ`). -/
noncomputable def leafDepthMetaconcept {V : Type*} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (r : V) (f : ℝ≥0 → ℝ) : ℝ :=
  ∑ x ∈ G.leaves, f (leafDepth G r x : ℝ≥0)

/-- **Leaf depth sequence and the leaf depth metaconcept on tree shapes.** For a finite rooted tree
with `n ≥ 1` leaves and no vertex with exactly one child, the leaf depth sequence is ascending, has
`n` entries with multiplicities, and the first-order leaf depth metaconcept is both the sum over
leaves and the sum over this sequence. It is unchanged by any root-preserving digraph isomorphism,
so defines a statistic on tree shapes, including its restriction to binary tree shapes. When
`n = 1`, its value is `f 0`; when `n ≥ 2`, all leaf depths are at least one.

Finite vertex types represent the finite rooted trees in the source. Depth counts
edges, and `f : ℝ≥0 → ℝ` is arbitrary, allowing negative values and the depth-zero
one-vertex tree. The binary restriction is the instance in which every vertex has
zero or two children.

Source: M. Fischer, T. N. Hamann and K. Wicke, "Metaconcepts of rooted tree balance",
Bulletin of Mathematical Biology 87(9) (2025), 134, Section 2.1 (pp. 3–8),
Proposition 3.36 (p. 45), https://doi.org/10.1007/s11538-025-01509-y. -/
public theorem_wanted leafDepthMetaconcept_spec {V W : Type*} [Fintype V] [Fintype W]
    (G : Digraph V) [DecidableRel G.Adj] (r : V) (n : ℕ)
    (hrooted : G.IsRootedTree r)
    (hbranch : ∀ v, (Finset.univ.filter (G.Adj v)).card ≠ 1)
    (hn : 1 ≤ n) (hleaves : G.leaves.card = n) (f : ℝ≥0 → ℝ) :
    (leafDepthSequence G r).Pairwise (· ≤ ·) ∧
    (leafDepthSequence G r).length = n ∧
    (↑(leafDepthSequence G r) : Multiset ℕ) = G.leaves.val.map (leafDepth G r) ∧
    leafDepthMetaconcept G r f =
      ∑ x ∈ G.leaves, f (leafDepth G r x : ℝ≥0) ∧
    leafDepthMetaconcept G r f =
      ((leafDepthSequence G r).map fun d => f (d : ℝ≥0)).sum ∧
    (∀ (H : Digraph W) [DecidableRel H.Adj] (s : W) (e : V ≃ W),
      e r = s → (∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)) →
      leafDepthSequence G r = leafDepthSequence H s ∧
      leafDepthMetaconcept G r f = leafDepthMetaconcept H s f) ∧
    (n = 1 → leafDepthMetaconcept G r f = f 0) ∧
    (∀ x ∈ G.leaves, leafDepth G r x = 0 ↔ n = 1) ∧
    (2 ≤ n → ∀ x ∈ G.leaves, 1 ≤ leafDepth G r x)

end WantedExt.Biology.LeafDepthMetaconceptWanted
