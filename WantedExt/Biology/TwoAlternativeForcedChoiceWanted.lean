/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.BerryEsseenModel
public import MathlibExt.Probability.Quantile

/-! # Proportion correct in two-alternative forced choice -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace WantedExt.Biology.TwoAlternativeForcedChoiceWanted

/-- In a two-alternative forced-choice task, independent noise and signal observations have
laws `N(0, 1)` and `N(d', 1)`, where the second Gaussian parameter is the variance and `d'` is
any real number. Choosing the interval with the larger observation gives proportion correct
`P_C = Φ(d' / √2)` and, equivalently, `d' = √2 * Φ⁻¹(P_C)`.
Here `Φ` is `BerryEsseenModel.normalCDF` and `Φ⁻¹` is the standard normal `cdfQuantile`.

`signalFirst = true` places the signal in the first interval; `false` places it in the second.
The formula holds for both placements and hence for their random ordering. A strict comparison
counts a tie as incorrect; ties have probability zero, so any tie rule gives the same probability.
`HasLaw` includes almost-everywhere measurability, and `P_C ∈ (0, 1)` ensures quantile inversion.

Source: H. Stanislaw and N. Todorov, "Calculation of signal detection theory measures",
Behavior Research Methods, Instruments, & Computers 31(1) (1999), 137–149, Equation 11,
p. 143; forced-choice response-bias discussion, p. 141 (citing Green and Swets, 1966,
pp. 45–49). Publication record: https://pubmed.ncbi.nlm.nih.gov/10495845/. -/
public theorem_wanted proportionCorrect_eq_normalCDF
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X_N X_S : Ω → ℝ) (d' : ℝ)
    (hNoise : HasLaw X_N (gaussianReal 0 1) P)
    (hSignal : HasLaw X_S (gaussianReal d' 1) P)
    (hIndependent : IndepFun X_N X_S P) (signalFirst : Bool) :
    let X₁ := if signalFirst then X_S else X_N
    let X₂ := if signalFirst then X_N else X_S
    let P_C := P.real {ω | if signalFirst then X₂ ω < X₁ ω else X₁ ω < X₂ ω}
    P_C = BerryEsseenModel.normalCDF (d' / Real.sqrt 2) ∧
      P_C ∈ Set.Ioo (0 : ℝ) 1 ∧
      d' = Real.sqrt 2 * cdfQuantile (gaussianReal 0 1) P_C ∧
      P {ω | X₁ ω = X₂ ω} = 0

end WantedExt.Biology.TwoAlternativeForcedChoiceWanted
