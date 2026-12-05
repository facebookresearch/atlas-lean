/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Riemannian.RoundSphere

/-!
# Tests for the round metric on the unit sphere

These examples use the round metric on the two-sphere in `EuclideanSpace ℝ (Fin 3)` and on a unit
sphere in a general inner product space, show that stereographic projection is an isometry at the
antipode of its pole, and state local conformal flatness.
-/

@[expose] public section

open Metric Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace MathlibExtTest.Geometry.Manifold.Riemannian.RoundSphere

-- The round metric on the two-sphere.
noncomputable example :
    have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2 + 1))
    Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ TangentSpace (𝓡 2) p) :=
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2 + 1))
  roundSphereMetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

-- The round metric is induced by the inclusion.
example (p : sphere (0 : E) 1) (ξ : TangentSpace (𝓡 n) p) :
    (roundSphereMetric (E := E)).inner p ξ ξ =
      ‖mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) p ξ‖ ^ 2 := by
  simp

-- At the antipode of its pole, stereographic projection preserves the round metric.
example (v : sphere (0 : E) 1) (ξ η : TangentSpace (𝓡 n) (-v)) :
    ⟪mvfderiv (𝓡 n) (stereographic' n v) (-v) ξ, mvfderiv (𝓡 n) (stereographic' n v) (-v) η⟫ =
      (roundSphereMetric (E := E)).inner (-v) ξ η := by
  rw [inner_mvfderiv_stereographic' v (-v) (ne_neg_of_mem_unit_sphere ℝ v).symm]
  have hv : ⟪(v : E), ((-v : sphere (0 : E) 1) : E)⟫ = -1 := by
    rw [coe_neg_sphere, inner_neg_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
    norm_num
  rw [hv]
  norm_num

-- Stereographic projection from `v` is defined on the complement of `v` and onto.
example (v : sphere (0 : E) 1) :
    (stereographicPartialDiffeomorph n v).source = {v}ᶜ ∧
      (stereographicPartialDiffeomorph n v).target = Set.univ := by
  simp

-- The round sphere is locally conformally flat.
example (p : sphere (0 : E) 1) :
    ∃ φ : PartialDiffeomorph (𝓡 n) (𝓡 n) (sphere (0 : E) 1) (EuclideanSpace ℝ (Fin n)) ∞,
      p ∈ φ.source ∧
      ∃ f : sphere (0 : E) 1 → ℝ, ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ f φ.source ∧
        (∀ x ∈ φ.source, 0 < f x) ∧
        ∀ x ∈ φ.source, ∀ a b : TangentSpace (𝓡 n) x,
          ⟪mvfderiv (𝓡 n) φ x a, mvfderiv (𝓡 n) φ x b⟫ =
            f x * (roundSphereMetric (E := E)).inner x a b :=
  exists_conformal_partialDiffeomorph_roundSphereMetric p

end MathlibExtTest.Geometry.Manifold.Riemannian.RoundSphere
