/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Parity of upward-ray crossings

Count the indices of a finite family of planar sets that meet the open vertical ray from the
query point. For polygon edges, use one index per boundary edge, and query off the boundary and
away from vertex abscissas: a ray then neither contains an edge nor hits a common endpoint.
-/

@[expose] public section

namespace EuclideanGeometry

/-- Returns `true` exactly when an odd number of members of `edges` meet the open upward ray
`{p | p.1 = q.1 ∧ q.2 < p.2}`. The ray excludes `q`, and each index is counted once, even if
its set meets the ray at more than one point. -/
noncomputable def verticalRayParity {ι : Type*} [Fintype ι] (edges : ι → Set (ℝ × ℝ))
    (q : ℝ × ℝ) : Bool := by
  classical
  exact ((Finset.univ.filter fun i ↦ ∃ p ∈ edges i, p.1 = q.1 ∧ q.2 < p.2).card % 2 == 1)

/-- Two eligible points with different labels cannot lie in the same component if the label
is constant on the eligible points of each component. The label need not be continuous or
locally constant on the whole ambient space. -/
theorem connectedComponentIn_ne_of_label_ne {X α : Type*} [TopologicalSpace X]
    {s eligible : Set X} {label : X → α} {p q : X}
    (hconst : ∀ x ∈ eligible, ∀ y ∈ eligible, y ∈ connectedComponentIn s x → label x = label y)
    (hp : p ∈ eligible) (hq : q ∈ eligible) (hqs : q ∈ s) (hne : label p ≠ label q) :
    connectedComponentIn s p ≠ connectedComponentIn s q := by
  intro heq
  apply hne
  apply hconst p hp q hq
  rw [heq]
  exact mem_connectedComponentIn hqs

end EuclideanGeometry
