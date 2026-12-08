/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import MathlibExt.Geometry.Manifold.Instances.PlaneCurve

@[expose] public section

open MvPolynomial
open scoped Manifold ContDiff

namespace MathlibExtTest.Geometry.Manifold.Instances.PlaneCurve

open ComplexPlaneCurve

/-! The complex circle `z ^ 2 + w ^ 2 = 1` is a complex manifold. -/

/-- The polynomial `X 0 ^ 2 + X 1 ^ 2 - 1`. -/
noncomputable abbrev circle : MvPolynomial (Fin 2) ℂ := X 0 ^ 2 + X 1 ^ 2 - 1

theorem circle_nonsingular : ∀ p : ℂ × ℂ, polynomialFun circle p = 0 →
    eval ![p.1, p.2] (pderiv 0 circle) ≠ 0 ∨ eval ![p.1, p.2] (pderiv 1 circle) ≠ 0 := by
  intro p hp
  simp only [polynomialFun, circle, map_sub, map_add, map_pow, eval_X, map_one] at hp
  by_contra h
  push Not at h
  obtain ⟨h₀, h₁⟩ := h
  simp [circle, pderiv_X] at h₀ h₁
  simp [h₀, h₁] at hp

example : letI := polynomialChartedSpace circle circle_nonsingular;
    IsManifold 𝓘(ℂ) ω (ZeroSet (polynomialFun circle)) :=
  isManifold_polynomial circle circle_nonsingular

/-- The curve is Hausdorff and second countable, as a subspace of `ℂ × ℂ`. -/
example : T2Space (ZeroSet (polynomialFun circle)) ∧
    SecondCountableTopology (ZeroSet (polynomialFun circle)) :=
  ⟨inferInstance, inferInstance⟩

/-! The graph `w = exp z` of the exponential, a zero set of an analytic function. -/

theorem exp_analytic : ∀ p : ℂ × ℂ, p.2 - Complex.exp p.1 = 0 →
    AnalyticAt ℂ (fun p : ℂ × ℂ ↦ p.2 - Complex.exp p.1) p := fun _ _ ↦
  analyticAt_snd.sub (analyticAt_cexp.comp analyticAt_fst)

theorem exp_nonsingular : ∀ p : ℂ × ℂ, p.2 - Complex.exp p.1 = 0 →
    fderiv ℂ (fun p : ℂ × ℂ ↦ p.2 - Complex.exp p.1) p ≠ 0 := by
  intro p _
  rw [fderiv_ne_zero_iff ((exp_analytic p ‹_›).differentiableAt)]
  right
  simp

example : letI := chartedSpace exp_analytic exp_nonsingular;
    IsManifold 𝓘(ℂ) ω (ZeroSet fun p : ℂ × ℂ ↦ p.2 - Complex.exp p.1) :=
  isManifold exp_analytic exp_nonsingular

/-- Its charts are coordinate projections, and its inclusion in `ℂ × ℂ` is analytic. -/
example (p : ZeroSet fun p : ℂ × ℂ ↦ p.2 - Complex.exp p.1) :
    letI := chartedSpace exp_analytic exp_nonsingular;
    ((⇑(chartAt ℂ p) = fun q ↦ q.1.1) ∨ ⇑(chartAt ℂ p) = fun q ↦ q.1.2) ∧
      ContMDiff 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ω
        (Subtype.val : (ZeroSet fun p : ℂ × ℂ ↦ p.2 - Complex.exp p.1) → ℂ × ℂ) :=
  ⟨chartAt_eq_fst_or_snd exp_analytic exp_nonsingular p,
    contMDiff_val exp_analytic exp_nonsingular⟩

/-! The line `z + w = 0`: both partial derivatives are nonzero everywhere, and the chart at every
point is the first coordinate. -/

theorem line_analytic : ∀ p : ℂ × ℂ, p.1 + p.2 = 0 →
    AnalyticAt ℂ (fun p : ℂ × ℂ ↦ p.1 + p.2) p := fun _ _ ↦ analyticAt_fst.add analyticAt_snd

theorem fderiv_line (p : ℂ × ℂ) :
    fderiv ℂ (fun p : ℂ × ℂ ↦ p.1 + p.2) p = ContinuousLinearMap.fst ℂ ℂ ℂ +
      ContinuousLinearMap.snd ℂ ℂ ℂ :=
  (hasFDerivAt_fst.add hasFDerivAt_snd).fderiv

theorem line_nonsingular : ∀ p : ℂ × ℂ, p.1 + p.2 = 0 →
    fderiv ℂ (fun p : ℂ × ℂ ↦ p.1 + p.2) p ≠ 0 := fun p _ h ↦ by
  have := congrArg (fun φ : ℂ × ℂ →L[ℂ] ℂ ↦ φ (0, 1)) h
  simp [fderiv_line] at this

example (p : ZeroSet fun p : ℂ × ℂ ↦ p.1 + p.2) :
    (letI := chartedSpace line_analytic line_nonsingular; ⇑(chartAt ℂ p)) = fun q ↦ q.1.1 :=
  chartAt_eq_fst_of_fderiv_apply_snd_ne_zero line_analytic line_nonsingular (by simp [fderiv_line])

/-! At the point `(1, 0)` of the circle the partial derivative in `w` vanishes, so the chart there
is the second coordinate, and its inverse is a parametrization by `w`. -/

/-- The point `(1, 0)` of the circle. -/
noncomputable def circlePt : ZeroSet (polynomialFun circle) :=
  ⟨(1, 0), by simp [polynomialFun, circle]⟩

theorem fderiv_circle_apply_snd :
    fderiv ℂ (polynomialFun circle) circlePt.1 (0, 1) = 0 := by
  rw [fderiv_polynomialFun_apply_snd]
  simp [circle, circlePt, pderiv_X]

example : (letI := polynomialChartedSpace circle circle_nonsingular; ⇑(chartAt ℂ circlePt)) =
    fun q ↦ q.1.2 :=
  chartAt_eq_snd_of_fderiv_apply_snd_eq_zero _ _ fderiv_circle_apply_snd

example {z : ℂ} (hz : z ∈ (letI := polynomialChartedSpace circle circle_nonsingular;
    (chartAt ℂ circlePt).target)) :
    (letI := polynomialChartedSpace circle circle_nonsingular;
      ((chartAt ℂ circlePt).symm z : ℂ × ℂ)).2 = z :=
  chartAt_symm_apply_snd _ _ fderiv_circle_apply_snd hz

-- The inclusion of the circle into `ℂ × ℂ` is analytic for the charts of
-- `polynomialChartedSpace`.
example : letI := polynomialChartedSpace circle circle_nonsingular;
    ContMDiff 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ω (Subtype.val : ZeroSet (polynomialFun circle) → ℂ × ℂ) :=
  contMDiff_val _ _

end MathlibExtTest.Geometry.Manifold.Instances.PlaneCurve
