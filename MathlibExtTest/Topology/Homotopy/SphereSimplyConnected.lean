/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Topology.Homotopy.SphereSimplyConnected

/-!
# Tests for the simple connectivity of spheres

The theorems apply to the unit sphere of `ℝ³`, of every `ℝⁿ` with `n ≥ 3` and of the
infinite-dimensional space `ℓ²(ℕ, ℝ)`, and give that two paths in the sphere with the same
endpoints are homotopic.
-/

@[expose] public section

open Metric

namespace MathlibExtTest.Topology.Homotopy.SphereSimplyConnected

-- The unit sphere in `ℝ³` is simply connected.
example : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  simplyConnectedSpace_sphere_of_three_le_finrank (by simp)

-- The unit sphere in `ℝⁿ⁺³` is simply connected for every `n`.
example (n : ℕ) : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1) :=
  simplyConnectedSpace_sphere_of_three_le_finrank (by simp)

-- The unit sphere of the infinite-dimensional Hilbert space `ℓ²(ℕ, ℝ)` is simply connected: its
-- Hilbert basis is an infinite linearly independent family.
example : SimplyConnectedSpace (sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) := by
  have h := (default : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).orthonormal.linearIndependent
  have h2 : (2 : Cardinal) < Module.rank ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    (Cardinal.natCast_lt_aleph0 (n := 2)).trans_le (by simpa using h.cardinal_le_rank)
  exact simplyConnectedSpace_sphere h2

-- Consequence: in such a sphere any two paths with the same endpoints are homotopic.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hE : 3 ≤ Module.finrank ℝ E) {x y : sphere (0 : E) 1} (γ γ' : Path x y) :
    γ.Homotopic γ' :=
  have := simplyConnectedSpace_sphere_of_three_le_finrank hE
  SimplyConnectedSpace.paths_homotopic γ γ'

end MathlibExtTest.Topology.Homotopy.SphereSimplyConnected
