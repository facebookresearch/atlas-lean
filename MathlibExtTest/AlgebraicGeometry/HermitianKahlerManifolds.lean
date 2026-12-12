/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.HermitianKahlerManifolds
public import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Tests for Hermitian and Kähler manifolds

These examples build the flat Hermitian metric on `ℂⁿ`, the real part of the standard Hermitian
inner product, read off its fundamental form `ω(u, v) = Re ⟪i u, v⟫`, and check that it is Kähler.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.HermitianKahlerManifolds

open MathlibExt.AlgebraicGeometry KahlerClassGeometry ManifoldDifferentialForms
  HermitianKahlerManifolds
open scoped Manifold ContDiff

/-- The flat Hermitian metric on `ℂⁿ`: on every tangent space, the real inner product
`Re ⟪u, v⟫` of the standard Hermitian inner product. -/
def flatMetric (n : ℕ) : HermitianMetric n (Coordinates n) where
  __ := riemannianMetricVectorSpace (Coordinates n)
  contMDiff := (riemannianMetricVectorSpace (Coordinates n)).contMDiff.of_le le_top
  inner_tangentComplexStructure x u v := by
    let f : Coordinates n →ₗᵢ[ℝ] Coordinates n :=
      { toLinearMap := (tangentComplexStructure n).toLinearMap
        norm_map' w := by
          change ‖Complex.I • w‖ = ‖w‖
          rw [norm_smul, Complex.norm_I, one_mul] }
    exact f.inner_map_map u v

/-- The fundamental form of the flat metric is `ω(u, v) = Re ⟪i u, v⟫`. -/
example (n : ℕ) (x u v : Coordinates n) :
    (HermitianMetric.fundamentalForm (flatMetric n) ⟨x, by trivial⟩) ![u, v] =
      inner ℝ (Complex.I • u) v :=
  HermitianMetric.fundamentalForm_apply (flatMetric n) x u v

/-- The fundamental form of the flat metric is positive on complex lines. -/
example (n : ℕ) (x u : Coordinates n) :
    (HermitianMetric.fundamentalForm (flatMetric n) ⟨x, by trivial⟩)
      ![u, tangentComplexStructure n u] = ‖u‖ ^ 2 := by
  rw [HermitianMetric.fundamentalForm_apply_self_tangentComplexStructure]
  exact real_inner_self_eq_norm_sq u

/-- The flat metric on `ℂⁿ` is Kähler: its fundamental form is constant in the chart. -/
theorem flatMetric_isKahler (n : ℕ) : (flatMetric n).IsKahler := by
  set α := (flatMetric n).fundamentalForm
  have hconst (a z : Coordinates n) :
      chartForm ℝ (Coordinates n) (Coordinates n) α a z = α ⟨a, by trivial⟩ := by
    rw [chartForm]
    split_ifs with h
    swap
    · exact absurd (by simp [chartDomain]) h
    change (α ⟨a, by trivial⟩).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Coordinates n)
        (extChartAt 𝓘(ℝ, Coordinates n) a).symm z) = _
    rw [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, mfderiv_id]
    ext v
    rfl
  funext x
  change (extDerivWithin (chartForm ℝ (Coordinates n) (Coordinates n) α x.val)
    (chartDomain ℝ (Coordinates n) (Coordinates n) ⊤ x.val)
    (extChartAt 𝓘(ℝ, Coordinates n) x.val x.val)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Coordinates n) (extChartAt 𝓘(ℝ, Coordinates n) x.val)
        x.val) = 0
  rw [show chartForm ℝ (Coordinates n) (Coordinates n) α x.val = fun _ ↦ α ⟨x.val, by trivial⟩ from
    funext (hconst x.val)]
  have h0 : fderivWithin ℝ
      (fun _ : Coordinates n ↦ (α ⟨x.val, by trivial⟩ : Coordinates n [⋀^Fin 2]→L[ℝ] ℝ))
      (chartDomain ℝ (Coordinates n) (Coordinates n) ⊤ x.val)
      (extChartAt 𝓘(ℝ, Coordinates n) x.val x.val) = 0 :=
    fderivWithin_const_apply _
  unfold extDerivWithin
  have hz : ContinuousAlternatingMap.alternatizeUncurryFin
      (0 : Coordinates n →L[ℝ] Coordinates n [⋀^Fin 2]→L[ℝ] ℝ) = 0 :=
    map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Coordinates n) ℝ)
  erw [h0, hz]
  rfl

end MathlibExtTest.AlgebraicGeometry.HermitianKahlerManifolds
