/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.SmoothDependence
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.LinearAlgebra.Trace
import MathlibExt.Analysis.Matrix.DeterminantDerivative
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Volume preservation for divergence-free ordinary differential equations -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure Set
open scoped Matrix.Norms.Elementwise

namespace ODE

private theorem det_eq_one_of_variational {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A J : ℝ → Matrix ι ι ℝ} (hJ : ∀ t, HasDerivAt J (A t * J t) t)
    (h0 : J 0 = 1) (hA : ∀ t, (A t).trace = 0) (t : ℝ) : (J t).det = 1 := by
  have hd (s : ℝ) : DifferentiableAt ℝ (fun r ↦ (J r).det) s :=
    DifferentiableAt.matrix_det fun i j ↦
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hJ s) i) j).differentiableAt
  have hz (s : ℝ) : deriv (fun r ↦ (J r).det) s = 0 := by
    rw [Matrix.deriv_det_eq_trace_adjugate_mul _ _ (hJ s).differentiableAt]
    erw [(hJ s).deriv]
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_adjugate,
      Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, hA, smul_zero]
  simpa only [h0, Matrix.det_one] using is_const_of_deriv_eq_zero hd hz t 0

/-- Each bijective time map of a global flow of a continuously differentiable divergence-free
vector field on real coordinate space preserves additive Haar measure.

Sources: V. I. Arnold, *Mathematical Methods of Classical Mechanics*, §16, Liouville's theorem.
The determinant calculation uses Jacobi's formula applied to the variational equation. -/
theorem measurePreserving_of_trace_fderiv_eq_zero {ι : Type*} [Fintype ι]
    {V : (ι → ℝ) → ι → ℝ} (hV : ContDiff ℝ 1 V)
    (hdiv : ∀ x, LinearMap.trace ℝ (ι → ℝ) (fderiv ℝ V x).toLinearMap = 0)
    {φ : ℝ → (ι → ℝ) → ι → ℝ} (h0 : ∀ x, φ 0 x = x)
    (hφ : ∀ x t, HasDerivAt (fun s ↦ φ s x) (V (φ t x)) t)
    (t : ℝ) (hb : Function.Bijective (φ t)) (μ : Measure (ι → ℝ)) [IsAddHaarMeasure μ] :
    MeasurePreserving (φ t) μ μ := by
  classical
  let θ : ℝ × (ι → ℝ) → ι → ℝ := Function.uncurry φ
  have hm : MapsTo θ (univ ×ˢ univ) univ := mapsTo_univ _ _
  have hi : ∀ x ∈ (univ : Set (ι → ℝ)), θ (0, x) = x := fun x _ ↦ h0 x
  have hs : ∀ x ∈ (univ : Set (ι → ℝ)), IsIntegralCurveOn (fun s ↦ θ (s, x))
      (fun _ ↦ V) univ := fun x _ s _ ↦ (hφ x s).hasDerivWithinAt
  have hdiff (s : ℝ) (x : ι → ℝ) : DifferentiableAt ℝ (φ s) x :=
    (hasFDerivAt_solutions_initial isOpen_univ isOpen_univ isOpen_univ ordConnected_univ
      hV.contDiffOn hm hi hs (mem_univ 0) (mem_univ s) (mem_univ x)).differentiableAt
  have hdet (x : ι → ℝ) : (fderiv ℝ (φ t) x).det = 1 := by
    let J (s : ℝ) := LinearMap.toMatrix' (fderiv ℝ (φ s) x).toLinearMap
    let A (s : ℝ) := LinearMap.toMatrix' (fderiv ℝ V (φ s x)).toLinearMap
    have hv (s : ℝ) : HasDerivAt J (A s * J s) s := by
      rw [show A s * J s = LinearMap.toMatrix'
        ((fderiv ℝ V (φ s x)).toLinearMap.comp (fderiv ℝ (φ s) x).toLinearMap) from
          (LinearMap.toMatrix'_comp _ _).symm]
      refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
      exact hasDerivAt_pi.mp (hasDerivAt_fderiv_solutions_apply isOpen_univ isOpen_univ
        isOpen_univ ordConnected_univ hV.contDiffOn hm hi hs (mem_univ 0) (mem_univ s)
        (mem_univ x) (Pi.single j 1)) i
    have hJ0 : J 0 = 1 := by
      dsimp only [J]
      rw [show φ 0 = id from funext h0, fderiv_id]
      exact LinearMap.toMatrix'_id
    have htr (s : ℝ) : (A s).trace = 0 := by
      simpa only [A, LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ ι),
        LinearMap.toMatrix_eq_toMatrix'] using hdiv (φ s x)
    simpa only [J, LinearMap.det_toMatrix'] using det_eq_one_of_variational hv hJ0 htr t
  refine ⟨(Differentiable.continuous (hdiff t)).measurable, ?_⟩
  have he := map_withDensity_abs_det_fderiv_eq_addHaar μ MeasurableSet.univ.nullMeasurableSet
    (fun x _ ↦ (hdiff t x).hasFDerivAt.hasFDerivWithinAt) hb.1.injOn
  simpa [hdet, image_univ, hb.2.range_eq] using he

end ODE
