/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.PlaneSelfAdjointRoots

open Module LinearMap

-- On the complex plane there must be a root other than the two scalar signs.
example : ∃ S : End ℂ (EuclideanSpace ℂ (Fin 2)), IsSelfAdjoint S ∧ S ^ 2 = 1 ∧ S ≠ 1 ∧ S ≠ -1 := by
  by_contra! h
  apply infinite_selfAdjoint_sq_eq_one_plane ℂ
  apply (Set.toFinite ({1, -1} : Set (End ℂ (EuclideanSpace ℂ (Fin 2))))).subset
  intro S hS
  by_cases hp : S = 1
  · simp [hp]
  · simp [h S hS.1 hS.2 hp]

-- On a coordinate line every linear square root of the identity is one of the two scalar signs,
-- even without assuming self-adjointness.
example (K : Type*) [RCLike K] (T : End K K) (h : T ^ 2 = 1) : T = 1 ∨ T = -1 := by
  have hf (z : K) : T z = z * T 1 := by simpa using T.map_smul z (1 : K)
  have hsq := congrArg (fun S : End K K => S 1) h
  change T (T 1) = 1 at hsq
  rw [hf (T 1), ← pow_two] at hsq
  rcases sq_eq_one_iff.mp hsq with hp | hm
  · left; apply LinearMap.ext; intro z; simp [hf z, hp]
  · right; apply LinearMap.ext; intro z; simp [hf z, hm]
