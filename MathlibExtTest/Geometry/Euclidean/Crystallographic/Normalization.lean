/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.Crystallographic.Normalization

/-!
# Tests for the normalization of lattices and crystallographic groups

These examples check, in the plane, the maps scaling the orthogonal complement of a subspace: they
fix the subspace, scale its orthogonal complement, compose multiplicatively and change norms by at
most the factor. They also apply the normalization of discrete lattices preserved by isometries
and of crystallographic groups.
-/

@[expose] public section

open Module Submodule Submodule.IsFullScale AffineIsometryEquiv

namespace MathlibExtTest.Geometry.Euclidean.Crystallographic.Normalization

local notation "E²" => EuclideanSpace ℝ (Fin 2)

-- Scaling the orthogonal complement of a line fixes the line.
example (v : E²) (t : ℝ) : (ℝ ∙ v).orthogonalScaling t v = v :=
  Submodule.orthogonalScaling_of_mem _ t (Submodule.mem_span_singleton_self v)

-- It multiplies vectors orthogonal to the line by `t`.
example (v w : E²) (hw : w ∈ (ℝ ∙ v)ᗮ) (t : ℝ) : (ℝ ∙ v).orthogonalScaling t w = t • w := by
  rw [Submodule.orthogonalScaling_apply, (Submodule.starProjection_apply_eq_zero_iff _).2 hw,
    zero_add, sub_zero]

-- These maps compose multiplicatively, and the scaling by `1` is the identity.
example (U : Submodule ℝ E²) (s t : ℝ) (x : E²) :
    U.orthogonalScaling s (U.orthogonalScaling t x) = U.orthogonalScaling (s * t) x ∧
      U.orthogonalScaling 1 x = x :=
  ⟨U.orthogonalScaling_orthogonalScaling s t x, U.orthogonalScaling_one x⟩

-- Scaling by `t ∈ [0, 1]` shrinks norms by at most the factor `t`.
example (U : Submodule ℝ E²) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (x : E²) :
    t * ‖x‖ ≤ ‖U.orthogonalScaling t x‖ ∧ ‖U.orthogonalScaling t x‖ ≤ ‖x‖ := by
  refine ⟨U.mul_norm_le_norm_orthogonalScaling ht₀ ht₁ x, ?_⟩
  have := U.norm_orthogonalScaling_mono ht₀ ht₁ x
  rwa [Submodule.orthogonalScaling_one] at this

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

-- Normalization of a discrete lattice preserved by a set of linear isometries.
example (L : Submodule ℤ E) [DiscreteTopology L] (P : Set (E ≃ₗᵢ[ℝ] E))
    (hP : ∀ A ∈ P, ∀ v ∈ L, A v ∈ L) (hspan : span ℝ (L : Set E) = ⊤) :
    ∃ T : E ≃ₗ[ℝ] E, (∀ A ∈ P, ∀ x, T (A x) = A (T x)) ∧ (∀ v ∈ L, v ≠ 0 → 1 ≤ ‖T v‖) ∧
      ∃ u : Basis (Fin (finrank ℝ E)) ℝ E, ∀ i, (∃ v ∈ L, T v = u i) ∧ ‖u i‖ = 1 :=
  exists_linearEquiv_normalized_of_discreteTopology P hP hspan

-- Normalization of a crystallographic group.
example (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) (hΓ : IsCrystallographic Γ) :
    ∃ Γ' : Subgroup (E ≃ᵃⁱ[ℝ] E), IsCrystallographic Γ' ∧ Nonempty (Γ ≃* Γ') ∧
      (translationLattice Γ').IsFullScale ∧
      ∃ u : Basis (Fin (finrank ℝ E)) ℝ E, ∀ i, u i ∈ translationLattice Γ' ∧ ‖u i‖ = 1 :=
  hΓ.exists_normalized

end MathlibExtTest.Geometry.Euclidean.Crystallographic.Normalization
