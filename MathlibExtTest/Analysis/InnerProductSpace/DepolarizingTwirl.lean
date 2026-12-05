/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.DepolarizingTwirl
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Trace

@[expose] public section

namespace MathlibExtTest.Analysis.InnerProductSpace.DepolarizingTwirl

open MathlibExt.Analysis.InnerProductSpace.DepolarizingTwirl

/-!
# Tests for the depolarizing twirl

On the real plane `EuclideanSpace ℝ (Fin 2)`, the family of unitaries and probabilities that the
theorem gives averages the projection `(x, y) ↦ (x, 0)` to `(1 / 2) • 1` and the nilpotent shift
`(x, y) ↦ (y, 0)` to `0`, though neither is a multiple of the identity. No single unitary does
this: conjugation keeps the projection idempotent, and `(1 / 2) • 1` is not. The last check shows
that finite dimension is needed: in an infinite-dimensional space `finrank 𝕜 E = 0`, so the right
side is `0` for every operator, while the left side is `1` for the identity.
-/

noncomputable section Plane

/-- The real plane. -/
private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The first coordinate vector `(1, 0)`. -/
private abbrev e₀ : Plane := EuclideanSpace.single 0 1

/-- The second coordinate vector `(0, 1)`. -/
private abbrev e₁ : Plane := EuclideanSpace.single 1 1

/-- The projection `(x, y) ↦ (x, 0)`. -/
private def proj : Plane →L[ℝ] Plane := InnerProductSpace.rankOne ℝ e₀ e₀

/-- The nilpotent shift `(x, y) ↦ (y, 0)`. -/
private def shift : Plane →L[ℝ] Plane := InnerProductSpace.rankOne ℝ e₀ e₁

private theorem finrank_plane : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin

private theorem trace_proj : LinearMap.trace ℝ Plane (proj : Plane →ₗ[ℝ] Plane) = 1 := by
  simp [proj, InnerProductSpace.trace_rankOne]

private theorem trace_shift : LinearMap.trace ℝ Plane (shift : Plane →ₗ[ℝ] Plane) = 0 := by
  simp [shift, InnerProductSpace.trace_rankOne, EuclideanSpace.inner_single_left]

/-- The projection is not a multiple of the identity: it maps `(0, 1)` to `0`. -/
private theorem proj_ne_smul_one (c : ℝ) : proj ≠ c • 1 := by
  intro h
  have h₀ := congrArg (fun T : Plane →L[ℝ] Plane => (T e₀) 0) h
  have h₁ := congrArg (fun T : Plane →L[ℝ] Plane => (T e₁) 1) h
  simp [proj] at h₀ h₁
  linarith

/-- The shift is not a multiple of the identity: it maps `(0, 1)` to `(1, 0)`. -/
private theorem shift_ne_smul_one (c : ℝ) : shift ≠ c • 1 := by
  intro h
  have := congrArg (fun T : Plane →L[ℝ] Plane => (T e₁) 0) h
  simp [shift] at this

/-- One family of unitaries and probabilities, given by the theorem, averages the projection to
`(1 / 2) • 1` and the shift to `0`. -/
example : ∃ (ι : Type) (_ : Fintype ι) (U : ι → (Plane ≃ₗᵢ[ℝ] Plane)) (p : ι → ℝ),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      ∑ i, p i • (U i).conjStarAlgEquiv proj = (1 / 2 : ℝ) • 1 ∧
      ∑ i, p i • (U i).conjStarAlgEquiv shift = 0 := by
  obtain ⟨ι, _, U, p, hp, hsum, h⟩ := exists_conjStarAlgEquiv_oneDesign (𝕜 := ℝ) (E := Plane)
  refine ⟨ι, inferInstance, U, p, hp, hsum, ?_, ?_⟩
  · simpa [trace_proj, finrank_plane] using h proj
  · simpa [trace_shift] using h shift

/-- No single unitary realizes the completely depolarizing channel on the plane: conjugation maps
the idempotent projection to an idempotent, while `(tr proj / 2) • 1 = (1 / 2) • 1` is not one. -/
example (U : Plane ≃ₗᵢ[ℝ] Plane) :
    U.conjStarAlgEquiv proj ≠
      (LinearMap.trace ℝ Plane (proj : Plane →ₗ[ℝ] Plane) / (Module.finrank ℝ Plane : ℝ)) • 1 := by
  rw [trace_proj, finrank_plane]
  intro h
  have hidem : proj * proj = proj := by
    rw [ContinuousLinearMap.mul_def, proj, InnerProductSpace.rankOne_comp_rankOne]
    simp
  have key : ((1 : ℝ) / (2 : ℕ)) • (1 : Plane →L[ℝ] Plane) =
      ((1 : ℝ) / (2 : ℕ) * ((1 : ℝ) / (2 : ℕ))) • 1 := by
    calc ((1 : ℝ) / (2 : ℕ)) • (1 : Plane →L[ℝ] Plane) = U.conjStarAlgEquiv proj := h.symm
      _ = U.conjStarAlgEquiv (proj * proj) := by rw [hidem]
      _ = U.conjStarAlgEquiv proj * U.conjStarAlgEquiv proj := map_mul _ _ _
      _ = ((1 : ℝ) / (2 : ℕ) * ((1 : ℝ) / (2 : ℕ))) • 1 := by
        rw [h, smul_mul_smul_comm, one_mul]
  have := congrArg (fun T : Plane →L[ℝ] Plane => (T e₀) 0) key
  norm_num at this

end Plane

/-- Finite dimension cannot be dropped: on an infinite-dimensional space `finrank 𝕜 E = 0`, so the
right side vanishes for every operator `A`, while the left side is `1` for `A = 1`. -/
example {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [Nontrivial E] (hE : ¬FiniteDimensional 𝕜 E) :
    ¬∃ (ι : Type) (_ : Fintype ι) (U : ι → (E ≃ₗᵢ[𝕜] E)) (p : ι → ℝ),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
        ∀ A : E →L[𝕜] E, ∑ i, (p i : 𝕜) • (U i).conjStarAlgEquiv A
          = (LinearMap.trace 𝕜 E (A : E →ₗ[𝕜] E) / (Module.finrank 𝕜 E : 𝕜)) • (1 : E →L[𝕜] E) := by
  rintro ⟨ι, _, U, p, -, hsum, h⟩
  have h1 := h 1
  rw [Module.finrank_of_not_finite hE, Nat.cast_zero, div_zero, zero_smul] at h1
  simp only [map_one, ← Finset.sum_smul] at h1
  rw [← RCLike.ofReal_sum, hsum, RCLike.ofReal_one, one_smul] at h1
  exact one_ne_zero h1

#print axioms exists_conjStarAlgEquiv_oneDesign

end MathlibExtTest.Analysis.InnerProductSpace.DepolarizingTwirl
