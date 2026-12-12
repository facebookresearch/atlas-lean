/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Importance sampling with a random weight numerator -/

@[expose] public section

open scoped ENNReal NNReal

namespace MeasureTheory

/-- Let `μ` be a reference measure, `q` an a.e. measurable nonnegative proposal density,
`p` a nonnegative factor, and `ν x` a measure for the auxiliary simulation at `x`. If the
mean numerator `p x * ∫ ω, b x ω ∂ν x` vanishes a.e. where `q x = 0`, then integrating the
random weight `p x * b x ω / q x` times a real observable `f x`, first over the simulation
and then against `q dμ`, integrates the mean numerator times `f` against `μ`. Division by
zero is zero. The integral identity uses total Bochner integrals; for probability laws and
integrable observables it is exact unbiasedness for the unnormalized target, not for a
ratio of random sample totals.

Sources: Derived here from change of density and linearity, for the random numerator in
T. Toni and M. P. H. Stumpf, *Bioinformatics* 26 (2010), §2.1, MS2.2, doi:10.1093/bioinformatics/btp619. -/
theorem integral_randomWeight_div_proposal {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure X) (ν : X → Measure Ω) (p q : X → ℝ≥0) (b : X → Ω → ℝ) (f : X → ℝ)
    (hq : AEMeasurable q μ)
    (hs : ∀ᵐ x ∂μ, q x = 0 → (p x : ℝ) * (∫ ω, b x ω ∂ν x) = 0) :
    (∫ x, (∫ ω, ((p x : ℝ) * b x ω / q x) * f x ∂ν x)
      ∂(μ.withDensity fun x ↦ (q x : ℝ≥0∞))) =
      ∫ x, ((p x : ℝ) * (∫ ω, b x ω ∂ν x)) * f x ∂μ := by
  rw [integral_withDensity_eq_integral_smul₀ hq]
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  simp only [integral_mul_const, integral_div, integral_const_mul, NNReal.smul_def, smul_eq_mul]
  by_cases h : q x = 0
  · simp [h, hx h]
  · have h' : (q x : ℝ) ≠ 0 := by exact_mod_cast h
    field_simp [h'] <;> ring

end MeasureTheory
