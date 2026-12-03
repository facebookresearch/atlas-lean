/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Inverse-tail equation for splitting trees

Notation for the death kernel and Volterra equation of A. Lambert,
arXiv:1710.02220v1, Theorem 1, equations (2)–(4). Both time arguments in (2) are
calendar times; both occurrences of `T - ·` in (3) convert depths to calendar times.
-/

@[expose] public section

open MeasureTheory Set Real

namespace MathlibExt.Probability.ReducedSplitting

/-- Death-time density at `v ≥ b` for a branch born at `b`, with calendar-time/age hazard `μ`.
Only the triangle `0 ≤ b ≤ v ≤ T` is used. -/
noncomputable def deathKernel (μ : ℝ → ℝ → ℝ) (b v : ℝ) : ℝ :=
  μ v (v - b) * exp (-(∫ u in b..v, μ u (u - b)))

/-- The finite-horizon classical initial-value equation. At the endpoints the derivative
is taken from within the interval, and neither rates nor solutions outside it are specified. -/
def SolvesInverseTail (birth : ℝ → ℝ) (μ : ℝ → ℝ → ℝ) (T : ℝ) (F : ℝ → ℝ) : Prop :=
  F 0 = 1 ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt F
    (birth (T - t) * (F t - ∫ s in 0..t, F s * deathKernel μ (T - t) (T - s))) (Icc 0 T) t

/-- Integral form of (3). The integrability clause excludes interpreting a divergent
Bochner integral by its default value. Uniqueness is equality only on `[0,T]`. -/
def SolvesIntegratedTail (birth : ℝ → ℝ) (μ : ℝ → ℝ → ℝ) (T : ℝ) (F : ℝ → ℝ) : Prop :=
  let rhs := fun t => birth (T - t) * (F t - ∫ s in 0..t, F s * deathKernel μ (T - t) (T - s))
  ContinuousOn F (Icc 0 T) ∧ IntervalIntegrable rhs volume 0 T ∧
    ∀ t ∈ Icc 0 T, F t = 1 + ∫ u in 0..t, rhs u

/-- At the origin the history integral in the classical equation drops out; the initial
slope is the birth rate at the *observation* time, not at the root time. -/
theorem hasDerivWithinAt_origin {birth : ℝ → ℝ} {μ : ℝ → ℝ → ℝ} {T : ℝ} {F : ℝ → ℝ}
    (hT : 0 ≤ T) (h : SolvesInverseTail birth μ T F) :
    HasDerivWithinAt F (birth T) (Icc 0 T) 0 := by
  simpa [h.1] using h.2 0 ⟨le_rfl, hT⟩

/-- Explicit inverse-tail candidate for age-independent mortality: the calendar-time integral
immediately following (3) in Lambert, with net rate `birth - death`. -/
noncomputable def ageIndependentScale (birth death : ℝ → ℝ) (T t : ℝ) : ℝ :=
  1 + ∫ s in T - t..T, birth s * exp (∫ u in s..T, birth u - death u)

/-- In the time-homogeneous case the age-independent integral after (3) reduces, in depth
coordinates, to `1 + ∫₀ᵗ b exp((b-d)s) ds`. This definition does not branch on criticality. -/
noncomputable def homogeneousScale (b d t : ℝ) : ℝ :=
  1 + ∫ s in 0..t, b * exp ((b - d) * s)

/-- Calendar and depth coordinates give the same scale for constant rates. -/
theorem ageIndependentScale_const (b d T t : ℝ) :
    ageIndependentScale (fun _ => b) (fun _ => d) T t = homogeneousScale b d t := by
  simp only [ageIndependentScale, homogeneousScale, intervalIntegral.integral_const, smul_eq_mul]
  congr 1
  conv_lhs => arg 1; intro s; rw [mul_comm (T - s) (b - d)]
  simpa using intervalIntegral.integral_comp_sub_left (fun x => b * exp ((b - d) * x))
    (a := T - t) (b := T) T

/-- Evaluation of the integral for distinct rates, including the subcritical case `b < d`. -/
theorem homogeneousScale_of_ne {b d : ℝ} (h : b ≠ d) (t : ℝ) :
    homogeneousScale b d t = 1 + b / (b - d) * (exp ((b - d) * t) - 1) := by
  rw [homogeneousScale, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left exp (sub_ne_zero.mpr h), integral_exp]
  simp [div_eq_mul_inv, mul_assoc]

/-- Differentiating the scale integral works at criticality without dividing by net growth. -/
theorem hasDerivAt_homogeneousScale (b d t : ℝ) :
    HasDerivAt (homogeneousScale b d) (b * exp ((b - d) * t)) t := by
  have h : Continuous (fun s : ℝ => b * exp ((b - d) * s)) := by fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).const_add 1

/-- For constant mortality the kernel depends only on elapsed time, not on absolute time. -/
theorem deathKernel_const (d b v : ℝ) : deathKernel (fun _ _ => d) b v =
    d * exp (-((v - b) * d)) := by simp [deathKernel]

/-- Evaluation of (4) at equal rates, without a zero denominator. -/
theorem homogeneousScale_critical (b t : ℝ) : homogeneousScale b b t = 1 + b * t := by
  simp [homogeneousScale, mul_comm]

/-- The constant-rate integral actually solves the classical age-dependent equation with
constant kernel, including at criticality. The convolution is evaluated by differentiating
`(F(s) - exp((b-d)s)) * exp(-d(t-s))` with respect to `s`. -/
theorem homogeneousScale_solves (b d T : ℝ) :
    SolvesInverseTail (fun _ => b) (fun _ _ => d) T (homogeneousScale b d) := by
  refine ⟨by simp [homogeneousScale], ?_⟩
  intro t _
  let F := homogeneousScale b d
  let E := fun s : ℝ => exp ((b - d) * s)
  let K := fun s : ℝ => exp (-((t - s) * d))
  have hE (s : ℝ) : HasDerivAt E ((b - d) * E s) s := by
    simpa [E, mul_comm] using (((hasDerivAt_id s).const_mul (b - d)).exp)
  have hK (s : ℝ) : HasDerivAt K (d * K s) s := by
    simpa [K, mul_comm] using ((((hasDerivAt_id s).const_sub t).mul_const d).neg.exp)
  have hF (s : ℝ) : HasDerivAt F (b * E s) s := hasDerivAt_homogeneousScale ..
  have hconv : (∫ s in 0..t, F s * (d * K s)) = F t - E t := by
    have hprim (s : ℝ) : HasDerivAt (fun y => (F y - E y) * K y) (F s * (d * K s)) s := by
      convert ((hF s).sub (hE s)).mul (hK s) using 1
      simp only [Pi.sub_apply]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hprim s)]
    · simp [F, E, K, homogeneousScale]
    · have hcF := continuous_iff_continuousAt.mpr fun s => (hF s).continuousAt
      have hcK := continuous_iff_continuousAt.mpr fun s => (hK s).continuousAt
      exact (hcF.mul (continuous_const.mul hcK)).intervalIntegrable _ _
  have hk (s : ℝ) : deathKernel (fun _ _ => d) (T - t) (T - s) = d * K s := by
    rw [deathKernel_const, show T - s - (T - t) = t - s by ring]
  simp_rw [hk]
  change HasDerivWithinAt F (b * (F t - ∫ s in 0..t, F s * (d * K s))) _ t
  rw [hconv, sub_sub_cancel]
  exact (hF t).hasDerivWithinAt

end MathlibExt.Probability.ReducedSplitting
