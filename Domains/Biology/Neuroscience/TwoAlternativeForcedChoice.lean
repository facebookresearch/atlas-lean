/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseenModel
public import MathlibExt.Probability.Quantile

import MathlibExt.Probability.Distributions.GaussianCdf

/-!
# Proportion correct in two-alternative forced choice

In a two-alternative forced-choice task with independent equal-variance Gaussian noise and signal
observations, the proportion of correct "larger observation wins" responses is `Φ(d' / √2)` for
both interval orders, lies strictly inside `(0, 1)`, inverts through the standard normal quantile
to `d' = √2 * Φ⁻¹(P_C)`, and ties have probability zero. The difference of the observations has
law `N(d', 2)`; standardizing it and using negation symmetry of `N(0, 1)` gives the formula, while
strict monotonicity of the Gaussian cdf gives the range and the quantile inversion.

## References

* H. Stanislaw and N. Todorov, "Calculation of signal detection theory measures",
  Behavior Research Methods, Instruments, & Computers 31(1) (1999), 137–149, Equation 11,
  p. 143; forced-choice response-bias discussion, p. 141 (citing Green and Swets, 1966,
  pp. 45–49). Publication record: https://pubmed.ncbi.nlm.nih.gov/10495845/.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Domains.Biology.Neuroscience.TwoAlternativeForcedChoice

/-- The cdf of a real Gaussian law with positive variance takes values strictly inside `(0, 1)`.
Strict monotonicity gives `cdf (x - 1) < cdf x < cdf (x + 1)`, and the global bounds
`0 ≤ cdf ≤ 1` close both sides. -/
private theorem cdf_gaussianReal_mem_Ioo {μ : ℝ} {v : NNReal} (hv : v ≠ 0) (x : ℝ) :
    cdf (gaussianReal μ v) x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hs : StrictMono (cdf (gaussianReal μ v)) := strictMono_cdf_gaussianReal μ hv
  constructor
  · calc (0 : ℝ) ≤ cdf (gaussianReal μ v) (x - 1) := cdf_nonneg _ _
      _ < cdf (gaussianReal μ v) x := hs (sub_one_lt x)
  · calc cdf (gaussianReal μ v) x < cdf (gaussianReal μ v) (x + 1) := hs (lt_add_one x)
      _ ≤ 1 := cdf_le_one _ _

/-- The difference of independent signal and noise observations has law `N(d', 2)`. Negation
fixes `N(0, 1)`, independence is preserved under negation, and the sum of independent Gaussians
adds means and variances. -/
private theorem hasLaw_diff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X_N X_S : Ω → ℝ} {d' : ℝ}
    (hNoise : HasLaw X_N (gaussianReal 0 1) P)
    (hSignal : HasLaw X_S (gaussianReal d' 1) P)
    (hIndependent : IndepFun X_N X_S P) :
    HasLaw (fun ω => X_S ω - X_N ω) (gaussianReal d' 2) P := by
  have hNeg : HasLaw (-X_N) (gaussianReal 0 1) P := by
    simpa only [neg_zero] using gaussianReal_neg hNoise
  have hIndep : IndepFun X_S (-X_N) P := hIndependent.symm.neg_right
  have hAdd := gaussianReal_add_gaussianReal_of_indepFun hIndep hSignal hNeg
  have h11 : (1 : NNReal) + 1 = 2 := by norm_num
  refine ⟨hSignal.aemeasurable.sub hNoise.aemeasurable, ?_⟩
  have hfun : (fun ω => X_S ω - X_N ω) = X_S + -X_N := funext fun ω => sub_eq_add_neg _ _
  rw [hfun, hAdd, add_zero, h11]

/-- The upper tail of `N(d', 2)` above `0` equals `Φ(d' / √2)`: the tail is the complement of
`Iic 0`, and the cdf at `0` standardizes to `Φ(-d'/√2) = 1 - Φ(d'/√2)`. -/
private theorem tail_gaussianReal_two (d' : ℝ) :
    (gaussianReal d' 2).real (Set.Ioi 0) = BerryEsseenModel.normalCDF (d' / Real.sqrt 2) := by
  have h2 : ((2 : NNReal) : ℝ) = 2 := by norm_num
  have hcdf : cdf (gaussianReal d' 2) 0 = 1 - BerryEsseenModel.normalCDF (d' / Real.sqrt 2) := by
    have hstd := cdf_gaussianReal_eq_std d' (0 : ℝ) (v := (2 : NNReal)) two_ne_zero
    rw [h2] at hstd
    have hneg : (0 - d') / Real.sqrt 2 = -(d' / Real.sqrt 2) := by ring
    rw [hneg, cdf_gaussianReal_neg] at hstd
    exact hstd
  have htail : (gaussianReal d' 2).real (Set.Ioi 0) = 1 - cdf (gaussianReal d' 2) 0 := by
    have hcompl : Set.Ioi (0 : ℝ) = (Set.Iic (0 : ℝ))ᶜ := Set.compl_Iic.symm
    rw [hcompl, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real]
  rw [htail, hcdf]
  ring

/-- Ties have probability zero in both orientations: the difference has the atomless law
`N(d', 2)`, and each equality event is the preimage of `{0}` up to swapping the sides. -/
private theorem ties_null {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X_N X_S : Ω → ℝ} {d' : ℝ}
    (hNoise : HasLaw X_N (gaussianReal 0 1) P)
    (hSignal : HasLaw X_S (gaussianReal d' 1) P)
    (hIndependent : IndepFun X_N X_S P) :
    P {ω | X_S ω = X_N ω} = 0 ∧ P {ω | X_N ω = X_S ω} = 0 := by
  have hDiff := hasLaw_diff hNoise hSignal hIndependent
  have : NullSingletonClass (gaussianReal d' 2) :=
    nullSingletonClass_gaussianReal (μ := d') (v := (2 : NNReal)) two_ne_zero
  have hD0 : P ((fun ω => X_S ω - X_N ω) ⁻¹' {(0 : ℝ)}) = 0 := by
    have hmap := Measure.map_apply_of_aemeasurable hDiff.aemeasurable
      (measurableSet_singleton (0 : ℝ))
    rw [hDiff.map_eq, measure_singleton] at hmap
    exact hmap.symm
  have hSN : P {ω | X_S ω = X_N ω} = 0 := by
    have hset : {ω : Ω | X_S ω = X_N ω} = (fun ω => X_S ω - X_N ω) ⁻¹' {(0 : ℝ)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
      exact sub_eq_zero.symm
    rw [hset]
    exact hD0
  have hNS : P {ω | X_N ω = X_S ω} = 0 := by
    have hset : {ω : Ω | X_N ω = X_S ω} = {ω : Ω | X_S ω = X_N ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      exact eq_comm
    rw [hset]
    exact hSN
  exact ⟨hSN, hNS⟩

/-- In a two-alternative forced-choice task, independent noise and signal observations have
laws `N(0, 1)` and `N(d', 1)`, where the second Gaussian parameter is the variance and `d'` is
any real number. Choosing the interval with the larger observation gives proportion correct
`P_C = Φ(d' / √2)` and, equivalently, `d' = √2 * Φ⁻¹(P_C)`.
Here `Φ` is `BerryEsseenModel.normalCDF` and `Φ⁻¹` is the standard normal `cdfQuantile`.

`signalFirst = true` places the signal in the first interval; `false` places it in the second.
The formula holds for both placements. A strict comparison
counts a tie as incorrect; ties have probability zero.
`HasLaw` includes almost-everywhere measurability, and `P_C ∈ (0, 1)` ensures quantile inversion.

Source: H. Stanislaw and N. Todorov, "Calculation of signal detection theory measures",
Behavior Research Methods, Instruments, & Computers 31(1) (1999), 137–149, Equation 11,
p. 143; forced-choice response-bias discussion, p. 141 (citing Green and Swets, 1966,
pp. 45–49). Publication record: https://pubmed.ncbi.nlm.nih.gov/10495845/. -/
public theorem proportionCorrect_eq_normalCDF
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
      P {ω | X₁ ω = X₂ ω} = 0 := by
  have hDiff := hasLaw_diff hNoise hSignal hIndependent
  have hEq : P.real {ω | X_N ω < X_S ω}
      = BerryEsseenModel.normalCDF (d' / Real.sqrt 2) := by
    have hset : {ω : Ω | X_N ω < X_S ω}
        = (fun ω => X_S ω - X_N ω) ⁻¹' (Set.Ioi (0 : ℝ)) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
      exact sub_pos.symm
    have hPmap : (P.map (fun ω => X_S ω - X_N ω)).real (Set.Ioi (0 : ℝ))
        = P.real ((fun ω => X_S ω - X_N ω) ⁻¹' (Set.Ioi (0 : ℝ))) :=
      map_measureReal_apply_of_aemeasurable hDiff.aemeasurable measurableSet_Ioi
    rw [hDiff.map_eq] at hPmap
    rw [hset, ← hPmap]
    exact tail_gaussianReal_two d'
  have hMem : P.real {ω | X_N ω < X_S ω} ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [hEq]
    exact cdf_gaussianReal_mem_Ioo (μ := (0 : ℝ)) (v := (1 : NNReal)) one_ne_zero _
  have hQuant : d' = Real.sqrt 2 * cdfQuantile (gaussianReal 0 1)
      (P.real {ω | X_N ω < X_S ω}) := by
    have hsne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hQ : cdfQuantile (gaussianReal 0 1) (P.real {ω | X_N ω < X_S ω})
        = d' / Real.sqrt 2 := by
      rw [hEq]
      exact cdfQuantile_cdf_of_strictMono (gaussianReal 0 1)
        (strictMono_cdf_gaussianReal (0 : ℝ) (v := (1 : NNReal)) one_ne_zero) _
    rw [hQ, mul_comm, div_mul_cancel₀ _ hsne]
  obtain ⟨hTieSN, hTieNS⟩ := ties_null hNoise hSignal hIndependent
  cases signalFirst
  · exact ⟨hEq, hMem, hQuant, hTieNS⟩
  · exact ⟨hEq, hMem, hQuant, hTieSN⟩

end Domains.Biology.Neuroscience.TwoAlternativeForcedChoice
