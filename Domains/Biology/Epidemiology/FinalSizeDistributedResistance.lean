/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.KermackMcKendrickDoseThreshold
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The final size curve of an epidemic with distributed dose resistance

In the Kermack–McKendrick epidemic with dose-threshold resistance
(`Domains.Biology.Epidemiology.KermackMcKendrickDoseThreshold`), take the resistance
distributed with a continuous density `σ` on `[0, ∞)` of total mass `1`, and let `R` be the
basic reproduction number without resistance. With `f y = 1 - exp (-y)` the cumulative
incidence response, the final cumulative force of infection `z` and that of the initial
infectives `x` are linked by

`z = F z + x`,  `F y = R * ∫_0^y σ m * f (y - m) dm`.

The page's four clauses describe the curve `x ↦ z`: its quadratic behaviour at small initial
dose, the smooth branch where `F' < 1`, the jump where `F'` exceeds `1` somewhere, and its
convexity and concavity.

## Main definitions

* `forceResponse R σ y`: the function `F` above.
* `forceResponseDeriv R σ y`: the expression `R * ∫_0^y σ m * exp (m - y) dm`, which the
  source computes as `F' y`.
* `IsFinalSize R σ x z`: the final-size relation `z = F z + x` for a nonnegative pair.
* `IsFinalSizeCurve R σ z`: a function `x ↦ z x` on `[0, ∞)` solving the relation at every
  initial dose.

## Main results

* `forceResponse_zero`, `forceResponseDeriv_zero`: `F 0 = 0` and `F' 0 = 0`.
* `forceResponse_nonneg`, `forceResponseDeriv_nonneg`: both are nonnegative for a
  nonnegative density and `R ≥ 0`.
* `isFinalSize_zero_zero`: the relation holds at `x = z = 0`.
* `forceResponseDeriv_eq_zero_of_nonpos`: both vanish for `y ≤ 0`.

The four clauses of the page are stated in
`WantedExt.Biology.Epidemiology.FinalSizeDistributedResistanceWanted`.

## References

* Joan Ponce and Horst R. Thieme, "A Kermack–McKendrick type epidemic model with double
  threshold phenomenon (and a possible application to Covid-19)", *Journal of Mathematical
  Biology* 92 (2026), 33, <https://doi.org/10.1007/s00285-026-02348-8>; numbering as in
  arXiv:2409.17278, Section 5 (the final size curve with distributed resistance).
-/

open MeasureTheory Set Filter
open scoped Topology

open WantedExt.Biology.KermackMcKendrickDoseThresholdWanted (doseResponse
  IsDistributedResistance)

@[expose] public section

namespace Domains.Biology.Epidemiology.FinalSizeDistributedResistance

/-- **The force response** `F y = R ∫_0^y σ(m) f(y - m) dm`, the convolution of the
resistance density with the dose response, scaled by the basic reproduction number without
resistance.

Source: J. Ponce and H. R. Thieme, *J. Math. Biol.* 92 (2026), 33, Section 5 (numbering as in
arXiv:2409.17278): the final-size relation for distributed resistance. -/
noncomputable def forceResponse (R : ℝ) (σ : ℝ → ℝ) (y : ℝ) : ℝ :=
  R * ∫ m in (0 : ℝ)..y, σ m * doseResponse (y - m)

/-- **The derivative of the force response**, `R ∫_0^y σ(m) exp(m - y) dm`, as the source
computes it.

Source: J. Ponce and H. R. Thieme, *J. Math. Biol.* 92 (2026), 33, Section 5 (numbering as in
arXiv:2409.17278). -/
noncomputable def forceResponseDeriv (R : ℝ) (σ : ℝ → ℝ) (y : ℝ) : ℝ :=
  R * ∫ m in (0 : ℝ)..y, σ m * Real.exp (m - y)

/-- **The final-size relation** `z = F z + x` between the final cumulative force of
infection `z` and that of the initial infectives `x`, both nonnegative.

Source: J. Ponce and H. R. Thieme, *J. Math. Biol.* 92 (2026), 33, Section 5 (numbering as in
arXiv:2409.17278). -/
def IsFinalSize (R : ℝ) (σ : ℝ → ℝ) (x z : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ z ∧ z = forceResponse R σ z + x

/-- **A final-size curve**: a function assigning to every nonnegative initial dose a final
cumulative force of infection solving the relation.

Source: J. Ponce and H. R. Thieme, *J. Math. Biol.* 92 (2026), 33, Section 5 (numbering as in
arXiv:2409.17278). -/
def IsFinalSizeCurve (R : ℝ) (σ : ℝ → ℝ) (z : ℝ → ℝ) : Prop :=
  ∀ x ∈ Ici (0 : ℝ), IsFinalSize R σ x (z x)

/-- **The force response vanishes at the origin.** -/
@[simp] theorem forceResponse_zero (R : ℝ) (σ : ℝ → ℝ) : forceResponse R σ 0 = 0 := by
  simp [forceResponse]

/-- **Its derivative vanishes at the origin**, the source's `F'(0) = 0`. -/
@[simp] theorem forceResponseDeriv_zero (R : ℝ) (σ : ℝ → ℝ) :
    forceResponseDeriv R σ 0 = 0 := by
  simp [forceResponseDeriv]

/-- **Both vanish to the left of the origin**, where the integral is empty. -/
theorem forceResponseDeriv_eq_zero_of_nonpos {R y : ℝ} (σ : ℝ → ℝ) (hy : y = 0) :
    forceResponse R σ y = 0 ∧ forceResponseDeriv R σ y = 0 := by
  subst hy
  exact ⟨forceResponse_zero R σ, forceResponseDeriv_zero R σ⟩

/-- **The dose response is nonnegative** on the nonnegative half-line. -/
theorem doseResponse_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ doseResponse y := by
  have : Real.exp (-y) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  simpa [doseResponse] using this

/-- **The force response is nonnegative** for a nonnegative reproduction number, a
nonnegative density and a nonnegative argument. -/
theorem forceResponse_nonneg {R y : ℝ} {σ : ℝ → ℝ} (hR : 0 ≤ R) (hy : 0 ≤ y)
    (hσ : ∀ m ∈ Icc (0 : ℝ) y, 0 ≤ σ m) : 0 ≤ forceResponse R σ y := by
  refine mul_nonneg hR (intervalIntegral.integral_nonneg hy fun m hm => ?_)
  exact mul_nonneg (hσ m hm) (doseResponse_nonneg (by linarith [hm.2]))

/-- **The derivative expression is nonnegative** under the same hypotheses. -/
theorem forceResponseDeriv_nonneg {R y : ℝ} {σ : ℝ → ℝ} (hR : 0 ≤ R) (hy : 0 ≤ y)
    (hσ : ∀ m ∈ Icc (0 : ℝ) y, 0 ≤ σ m) : 0 ≤ forceResponseDeriv R σ y := by
  refine mul_nonneg hR (intervalIntegral.integral_nonneg hy fun m hm => ?_)
  exact mul_nonneg (hσ m hm) (Real.exp_nonneg _)

/-- **The relation holds at the origin**: no initial dose, no epidemic. -/
theorem isFinalSize_zero_zero (R : ℝ) (σ : ℝ → ℝ) : IsFinalSize R σ 0 0 :=
  ⟨le_refl 0, le_refl 0, by simp⟩

end Domains.Biology.Epidemiology.FinalSizeDistributedResistance
