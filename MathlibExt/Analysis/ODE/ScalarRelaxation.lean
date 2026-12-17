/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.Analysis.ODE.CaratheodoryLinearSystem

/-!
# Scalar linear relaxation

The variation-of-constants formula for `z' = P(t) - α z` with initial value `z₀`.
The forcing need only be interval integrable: the relaxation is continuous and solves the
equation in integral form, and the derivative formula holds at the points of continuity of the
forcing.
-/

@[expose] public section

open Real Set MeasureTheory intervalIntegral

namespace MathlibExt.Biology.Dynamics.FeedForwardLoop

/-- The variation-of-constants solution of `z' = P(t) - α z`, `z(0) = z₀`:
`z(t) = z₀ e^{-α t} + ∫₀ᵗ e^{-α (t - s)} P(s) ds`. Used for `t ≥ 0`. -/
noncomputable def relaxation (α : ℝ) (P : ℝ → ℝ) (z₀ t : ℝ) : ℝ :=
  z₀ * exp (-α * t) + ∫ s in (0)..t, exp (-α * (t - s)) * P s

/-- **The relaxation with its decay factored out.** For a rate `α`, a forcing term `P`, an
initial value `z₀` and a time `t`, `relaxation α P z₀ t = e^{-α t} (z₀ + ∫₀ᵗ e^{α s} P(s) ds)`.

Source: standard (the variation-of-constants formula for `z' = P(t) - α z`). -/
theorem relaxation_eq_exp_mul (α : ℝ) (P : ℝ → ℝ) (z₀ t : ℝ) :
    relaxation α P z₀ t = exp (-α * t) * (z₀ + ∫ s in (0)..t, exp (α * s) * P s) := by
  unfold relaxation
  rw [mul_add, ← intervalIntegral.integral_const_mul]
  congr 1
  · ring
  · apply integral_congr
    intro s hs
    dsimp
    rw [← mul_assoc, ← exp_add]
    congr 2
    ring

/-- **Continuity of the relaxation.** For a rate `α`, an initial value `z₀` and a forcing term `P`
interval integrable on every bounded interval, `t ↦ relaxation α P z₀ t` is continuous.

Source: standard. -/
theorem continuous_relaxation {α : ℝ} {P : ℝ → ℝ} (z₀ : ℝ)
    (hP : ∀ a b, IntervalIntegrable P volume a b) : Continuous (relaxation α P z₀) := by
  have hInt (a b : ℝ) : IntervalIntegrable (fun s ↦ exp (α * s) * P s) volume a b :=
    (hP a b).continuousOn_mul (by fun_prop : Continuous fun s : ℝ ↦ exp (α * s)).continuousOn
  rw [show relaxation α P z₀ = fun t ↦ exp (-α * t) * (z₀ + ∫ s in (0)..t, exp (α * s) * P s)
    from funext (relaxation_eq_exp_mul α P z₀)]
  exact (by fun_prop : Continuous fun t : ℝ ↦ exp (-α * t)).mul
    (continuous_const.add (intervalIntegral.continuous_primitive hInt 0))

/-- **The relaxation in integral form.** For a rate `α`, an initial value `z₀`, a time `T ≥ 0`
and a forcing term `P` interval integrable on `[0, T]`,
`relaxation α P z₀ T = z₀ + ∫₀ᵀ (P(s) - α relaxation α P z₀ s) ds`: the relaxation solves
`z' = P - α z`, `z(0) = z₀`, in integral form, with no continuity of `P`.

Source: standard (the variation-of-constants formula); here derived from the Carathéodory
solutions of `x' = A x + B u` (`MathlibExt.Analysis.ODE.Caratheodory`) for `A = -α`, `B = 1`. -/
theorem relaxation_eq_add_integral {α : ℝ} {P : ℝ → ℝ} (z₀ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hP : IntervalIntegrable P volume 0 T) :
    relaxation α P z₀ T = z₀ + ∫ s in (0)..T, (P s - α * relaxation α P z₀ s) := by
  have hu : IntegrableOn P (Icc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 hP
  have hsol := (MathlibExt.Analysis.ODE.Caratheodory.isSolution_iff_integral
    (A := (-α) • ContinuousLinearMap.id ℝ ℝ) (B := ContinuousLinearMap.id ℝ ℝ) (x₀ := z₀) hT
    hu).1 (MathlibExt.Analysis.ODE.Caratheodory.isSolution_variationOfConstants hT hu)
  -- The exponential of `r • (-α • id)` is multiplication by `e^{-α r}`.
  have hexp (r v : ℝ) : (NormedSpace.exp (r • ((-α) • ContinuousLinearMap.id ℝ ℝ))) v =
      exp (-α * r) * v := by
    have h : r • ((-α) • ContinuousLinearMap.id ℝ ℝ) = algebraMap ℝ (ℝ →L[ℝ] ℝ) (-α * r) := by
      ext
      simp [Algebra.algebraMap_eq_smul_one]
      ring
    rw [h, ← NormedSpace.algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ]
    simp [Algebra.algebraMap_eq_smul_one, mul_comm]
  have hx (t : ℝ) : MathlibExt.Analysis.ODE.Caratheodory.variationOfConstants
      ((-α) • ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) 0 P z₀ t =
      relaxation α P z₀ t := by
    simp only [MathlibExt.Analysis.ODE.Caratheodory.variationOfConstants, sub_zero, hexp,
      ContinuousLinearMap.id_apply, relaxation]
    ring
  have hT' := hsol.2 T ⟨hT, le_rfl⟩
  rw [hx T] at hT'
  rw [hT']
  congr 1
  refine integral_congr fun s _ => ?_
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, hx s]
  ring

/-- The relaxation solves `z' = P - α z` at every time where the (locally integrable) forcing
term `P` is continuous. -/
theorem hasDerivAt_relaxation {α : ℝ} {P : ℝ → ℝ} (z₀ : ℝ)
    (hP : ∀ a b, IntervalIntegrable P volume a b) {t : ℝ} (ht : ContinuousAt P t) :
    HasDerivAt (relaxation α P z₀) (P t - α * relaxation α P z₀ t) t := by
  have hExp : Continuous (fun s : ℝ ↦ exp (α * s)) := by fun_prop
  have hInt (a b : ℝ) :
      IntervalIntegrable (fun s ↦ exp (α * s) * P s) volume a b :=
    (hP a b).continuousOn_mul hExp.continuousOn
  have hMeas : StronglyMeasurableAtFilter (fun s ↦ exp (α * s) * P s) (nhds t) volume := by
    refine ⟨Ioc (t - 1) (t + 1), Ioc_mem_nhds (by linarith) (by linarith), ?_⟩
    have hi := (hInt (t - 1) (t + 1)).def'
    rw [uIoc_of_le (by linarith : t - 1 ≤ t + 1)] at hi
    exact hi.aestronglyMeasurable
  have hFTC := integral_hasDerivAt_right (hInt 0 t) hMeas (hExp.continuousAt.mul ht)
  have hFactor (u : ℝ) := relaxation_eq_exp_mul α P z₀ u
  have h := (((hasDerivAt_id' t).const_mul (-α)).exp).mul (hFTC.const_add z₀)
  convert h using 1
  · funext u
    exact hFactor u
  · rw [hFactor t]
    have he : exp (-α * t) * exp (α * t) = 1 := by
      rw [← exp_add]
      simp
    linear_combination -P t * he

end MathlibExt.Biology.Dynamics.FeedForwardLoop
