/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphColorGadget

/-! # The local costs of the three-coloring gadget

The minimum cost of a vertex gadget is four, attained exactly at a one-hot color selection.
The minimum cost of a nonloop edge gadget is three, attained exactly when its endpoints
have no common selected color. These finite identities include either value of the reference.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget

-- The twelve vertex constraints have cost at least four.
theorem four_le_vertexCost (h : ℕ → Bool) (v : ℕ) :
    4 ≤ constraintListCost h (vertexConstraints v) := by
  simp only [constraintListCost, vertexConstraints, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, constraintCost]
  generalize h 0 = b
  generalize h (site v 0) = b0
  generalize h (site v 1) = b1
  generalize h (site v 2) = b2
  cases b <;> cases b0 <;> cases b1 <;> cases b2 <;> simp

-- Equality in the minimum vertex cost means exactly one selected color.
theorem vertexCost_eq_four_iff (h : ℕ → Bool) (v : ℕ) :
    constraintListCost h (vertexConstraints v) = 4 ↔ IsOneHot h v := by
  simp only [constraintListCost, vertexConstraints, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, constraintCost, IsOneHot, IsSelected]
  generalize h 0 = b
  generalize h (site v 0) = b0
  generalize h (site v 1) = b1
  generalize h (site v 2) = b2
  cases b <;> cases b0 <;> cases b1 <;> cases b2 <;> simp

-- The nine edge constraints have cost at least three, even for equal endpoints.
theorem three_le_edgeCost (h : ℕ → Bool) (u v : ℕ) :
    3 ≤ constraintListCost h (edgeConstraints (u, v)) := by
  simp only [constraintListCost, edgeConstraints, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, constraintCost]
  generalize h 0 = b
  generalize h (site u 0) = u0
  generalize h (site u 1) = u1
  generalize h (site u 2) = u2
  generalize h (site v 0) = v0
  generalize h (site v 1) = v1
  generalize h (site v 2) = v2
  cases b <;> cases u0 <;> cases u1 <;> cases u2 <;>
    cases v0 <;> cases v1 <;> cases v2 <;> simp

-- Equality in the minimum edge cost forbids a common selected color.
theorem edgeCost_eq_three_iff (h : ℕ → Bool) (u v : ℕ) :
    constraintListCost h (edgeConstraints (u, v)) = 3 ↔ HasDifferentSelectedColors h u v := by
  simp only [constraintListCost, edgeConstraints, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, constraintCost, HasDifferentSelectedColors, IsSelected]
  generalize h 0 = b
  generalize h (site u 0) = u0
  generalize h (site u 1) = u1
  generalize h (site u 2) = u2
  generalize h (site v 0) = v0
  generalize h (site v 1) = v1
  generalize h (site v 2) = v2
  cases b <;> cases u0 <;> cases u1 <;> cases u2 <;>
    cases v0 <;> cases v1 <;> cases v2 <;> simp

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget
