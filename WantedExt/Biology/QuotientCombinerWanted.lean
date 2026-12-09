/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.MultipleTesting.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Basic.ENNReal.Real

@[expose] public section

namespace WantedExt.Biology.QuotientCombinerWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.MultipleTesting
open scoped ENNReal

/-- The quotient `min (p / e) 1`, with extended nonnegative division: `0 / 0 = 0`,
positive `p / 0 = ∞`, and `p / ∞ = 0`. Clipping precedes conversion to a real value. -/
noncomputable def quotientCombiner (p : unitInterval) (e : ℝ≥0∞) : unitInterval :=
  ⟨(min (ENNReal.ofReal (p : ℝ) / e) 1).toReal, ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)⟩

/-- The quotient combiner sends an independent valid p-value and e-value to a valid p-value
and is admissible among functions nondecreasing in the p-value and nonincreasing in the e-value
that preserve validity for every independent eligible pair. Random variables are measurable;
`unitInterval` supplies the p-value range, and the lower Lebesgue integral of the extended
nonnegative e-value is at most one. Zero and infinity remain in the domains.

Source: N. Ignatiadis, R. Wang and A. Ramdas, "E-values as unnormalized weights in multiple
testing", Biometrika (2023), https://doi.org/10.1093/biomet/asad057, manuscript Section 3.1,
Theorem 3.1 and Remark 3.2; supplement Section S1.1(ii). -/
public theorem_wanted quotientCombiner_valid_and_admissible :
    (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (P : Ω → unitInterval) (E : Ω → ℝ≥0∞)
      (hPm : Measurable P) (hEm : Measurable E)
      (hP : IsValidPValue μ (fun ω => (P ω : ℝ)))
      (hE : (∫⁻ ω, E ω ∂μ) ≤ 1) (hPE : IndepFun P E μ),
      IsValidPValue μ (fun ω => (quotientCombiner (P ω) (E ω) : ℝ))) ∧
    (∀ (F : unitInterval → ℝ≥0∞ → unitInterval)
      (hFp : ∀ e, Monotone (fun p => F p e))
      (hFe : ∀ p, Antitone (F p))
      (hFvalid : ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
        [IsProbabilityMeasure μ] (P : Ω → unitInterval) (E : Ω → ℝ≥0∞)
        (hPm : Measurable P) (hEm : Measurable E)
        (hP : IsValidPValue μ (fun ω => (P ω : ℝ)))
        (hE : (∫⁻ ω, E ω ∂μ) ≤ 1) (hPE : IndepFun P E μ),
        IsValidPValue μ (fun ω => (F (P ω) (E ω) : ℝ)))
      (hFle : ∀ p e, F p e ≤ quotientCombiner p e),
      ¬ ∃ p e, F p e < quotientCombiner p e)

end WantedExt.Biology.QuotientCombinerWanted
