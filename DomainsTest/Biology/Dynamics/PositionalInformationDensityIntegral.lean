/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.PositionalInformationDensityIntegral

/-!
# Positional information for linear Gaussian channels

`DomainsTest.Biology.Dynamics.PositionalInformationDensityIntegral.linear_channels`
specializes the density theorem to a uniform prior on `[0, 2]`, unit noise and mean slope `2`
or `-2`. It computes the Gaussian approximation and characterizes zero density information by
independence.

Source: J. O. Dubuis, G. Tkačik, E. F. Wieschaus, T. Gregor and W. Bialek,
"Positional information, in bits", PNAS 110(41) (2013), 16301–16308, Eqs. (1)–(4),
https://doi.org/10.1073/pnas.1315642110.
-/

namespace DomainsTest.Biology.Dynamics.PositionalInformationDensityIntegral

open MeasureTheory ProbabilityTheory
open scoped ContDiff
open Domains.Biology.Dynamics.PositionalInformation

private theorem linear_channels (increasing : Bool)
    (pCond : ℝ → (Fin 1 → ℝ) → ℝ) (μ : ProbabilityMeasure (ℝ × (Fin 1 → ℝ)))
    (hpCond : Measurable (fun z : ℝ × (Fin 1 → ℝ) => pCond z.1 z.2))
    (hConditional : ∀ x ∈ Set.Icc (0 : ℝ) 2,
      Integrable (pCond x) volume ∧ ∫ g, pCond x g = 1)
    (hJoint : μ.toMeasure = ((volume.restrict (Set.Icc (0 : ℝ) 2)).prod volume).withDensity
      (fun z => ENNReal.ofReal ((1 / 2 : ℝ) * pCond z.1 z.2)))
    (hPrior : μ.toMeasure.map Prod.fst = (volume.restrict (Set.Icc (0 : ℝ) 2)).withDensity
      (fun _ => ENNReal.ofReal (1 / 2 : ℝ)))
    (hMarginal : μ.toMeasure.map Prod.snd = volume.withDensity
      (fun g => ENNReal.ofReal (marginalDensity 1 2 (fun _ => 1 / 2) pCond g)))
    (hAC : μ.toMeasure ≪ productMarginals 1 μ)
    (hLLR : Integrable (llr μ.toMeasure (productMarginals 1 μ)) μ.toMeasure)
    (hInformation : Integrable
      (fun z : ℝ × (Fin 1 → ℝ) => (1 / 2 : ℝ) * pCond z.1 z.2 *
        Real.logb 2 (pCond z.1 z.2 / marginalDensity 1 2 (fun _ => 1 / 2) pCond z.2))
      ((volume.restrict (Set.Icc (0 : ℝ) 2)).prod volume))
    (hInner : ∀ᵐ x ∂volume.restrict (Set.Icc (0 : ℝ) 2), Integrable
      (fun g => pCond x g * Real.logb 2
        (pCond x g / marginalDensity 1 2 (fun _ => 1 / 2) pCond g)) volume)
    (hGaussian : ∀ x ∈ Set.Icc (0 : ℝ) 2, ∀ g : ℝ,
      pCond x (fun _ => g) = gaussianPDFReal (if increasing then 2 * x else -(2 * x)) 1 g) :
    (densityInformation 1 2 (fun _ => 1 / 2) pCond = 0 ↔
      μ.toMeasure = productMarginals 1 μ) ∧
    gaussianApproximation 2 (fun x => if increasing then 2 * x else -(2 * x)) (fun _ => 1) =
      1 - Real.logb 2 (Real.sqrt (2 * Real.pi * Real.exp 1) / 2) := by
  let mean : ℝ → ℝ := fun x => if increasing then 2 * x else -(2 * x)
  have hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 2, ∀ g, 0 ≤ pCond x g := by
    intro x hx g
    have hg : g = fun _ => g 0 := by
      funext i
      exact congrArg g (Subsingleton.elim i 0)
    rw [hg, hGaussian x hx]
    exact gaussianPDFReal_nonneg _ _ _
  have hpriorInt : IntegrableOn (fun _ : ℝ => (1 / 2 : ℝ)) (Set.Icc (0 : ℝ) 2) := by
    exact integrable_const _
  have hpriorNorm : (∫ _ : ℝ in Set.Icc (0 : ℝ) 2, (1 / 2 : ℝ)) = 1 := by
    norm_num [integral_const, Measure.real, Real.volume_Icc]
  obtain ⟨hfinite, heq, _, hscalar⟩ := positionalInformation_eq_densityIntegral
    1 (by norm_num) 2 (by norm_num) (fun _ => 1 / 2) pCond μ measurable_const hpCond
    (by intros; norm_num) hnonneg hpriorInt hpriorNorm hConditional hJoint hPrior hMarginal
    hAC hLLR hInformation hInner
  have hprob : IsProbabilityMeasure (productMarginals 1 μ) := by
    unfold productMarginals
    infer_instance
  let _ := hprob
  have hzero : densityInformation 1 2 (fun _ => 1 / 2) pCond = 0 ↔
      μ.toMeasure = productMarginals 1 μ := by
    rw [← heq, ENNReal.toReal_eq_zero_iff, or_iff_left hfinite]
    change InformationTheory.klDiv μ.toMeasure (productMarginals 1 μ) /
      ENNReal.ofReal (Real.log 2) = 0 ↔ _
    rw [ENNReal.div_eq_zero_iff]
    simp only [ENNReal.ofReal_ne_top, or_false]
    exact InformationTheory.klDiv_eq_zero_iff
  have hsmooth : ContDiff ℝ ∞ mean := by
    cases increasing <;> dsimp [mean] <;> fun_prop
  have hmono : StrictMonoOn mean (Set.Icc (0 : ℝ) 2) ∨
      StrictAntiOn mean (Set.Icc (0 : ℝ) 2) := by
    cases increasing
    · right
      intro a _ b _ hab
      dsimp [mean]
      linarith
    · left
      intro a _ b _ hab
      dsimp [mean]
      linarith
  have hderiv : ∀ x : ℝ, deriv mean x ≠ 0 := by
    intro x
    cases increasing <;> simp [mean]
  have herror : ∀ x : ℝ, positionalError mean (fun _ => 1) x = 1 / 2 := by
    intro x
    cases increasing <;> norm_num [positionalError, mean]
  have hint : IntegrableOn (fun x => Real.logb 2
      (Real.sqrt (2 * Real.pi * Real.exp 1) * positionalError mean (fun _ => 1) x))
      (Set.Icc (0 : ℝ) 2) := by
    simp_rw [herror]
    exact integrable_const _
  obtain ⟨_, _, happ⟩ := hscalar mean (fun _ => 1) rfl (by intros; rfl)
    hsmooth hmono measurable_const (by intros; norm_num) (by intro x _; exact hderiv x)
    (by
      intro x hx g
      let v : NNReal := ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩
      change pCond x (fun _ => g) = gaussianPDFReal (mean x) v g
      have hv : v = 1 := by
        ext
        change (1 : ℝ) ^ 2 = 1
        norm_num
      rw [hv]
      exact hGaussian x hx g) hint
  refine ⟨hzero, ?_⟩
  rw [happ]
  simp_rw [herror]
  norm_num [integral_const, Measure.real, Real.volume_Icc, Real.logb, mul_one_div]
  ring

end DomainsTest.Biology.Dynamics.PositionalInformationDensityIntegral
