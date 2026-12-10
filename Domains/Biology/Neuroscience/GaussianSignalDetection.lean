/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.BerryEsseenModel
public import Domains.Biology.Neuroscience.LinearZROC


/-!
# Sensitivity and response bias in Gaussian yes/no detection

`WantedExt.Biology.GaussianSignalDetectionWanted.criterionLocation` measures the criterion
relative to the midpoint of the Gaussian means, and
`WantedExt.Biology.GaussianSignalDetectionWanted.likelihoodRatio` is the signal-to-noise
density ratio at the response criterion `k`.

## Main results

`WantedExt.Biology.GaussianSignalDetectionWanted.sensitivity_responseBias` gives the rate
formulas, unique parameter recovery for interior rates, logarithmic likelihood-ratio identities,
and criterion movement for every real sensitivity. The proof uses the public linear zROC
identities, continuity and the endpoint limits of the Gaussian CDF, and density algebra.

## References

H. Stanislaw and N. Todorov, "Calculation of signal detection theory measures",
Behavior Research Methods, Instruments, & Computers 31(1) (1999), 137–149, equal-variance
model p. 138, Equation 1, Equations 5–6 and criterion formula pp. 141–142, and z-space ROC
slope p. 143, https://pubmed.ncbi.nlm.nih.gov/10495845/.
-/

@[expose] public section

namespace WantedExt.Biology.GaussianSignalDetectionWanted

open ProbabilityTheory
open WantedExt.Biology.LinearZROCWanted (falseAlarmRate hitRate normalScore)

/-- Criterion location relative to the midpoint of the two Gaussian means. -/
noncomputable def criterionLocation (d k : ℝ) : ℝ := k - d / 2

/-- Signal-to-noise density ratio at the response criterion. -/
noncomputable def likelihoodRatio (d k : ℝ) : ℝ :=
  gaussianPDFReal 0 1 (k - d) / gaussianPDFReal 0 1 k

private theorem normalCDF_range (p : ℝ) (hp : p ∈ Set.Ioo 0 1) :
    ∃ x : ℝ, BerryEsseenModel.normalCDF x = p := by
  have he : BerryEsseenModel.normalCDF =
      fun x : ℝ ↦ ∫ t in Set.Iic x, gaussianPDFReal 0 1 t := by
    funext x
    rw [BerryEsseenModel.normalCDF, cdf_eq_real, MeasureTheory.measureReal_def,
      gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal]
    exact MeasureTheory.integral_nonneg (gaussianPDFReal_nonneg 0 1)
  have hc : Continuous BerryEsseenModel.normalCDF := by
    rw [he, continuous_iff_continuousAt]
    intro x
    have hi := (integrable_gaussianPDFReal 0 1).integrableOn (s := Set.Iic (x + 1))
    exact hi.continuousOn_Iic_primitive_Iic.continuousAt (Iic_mem_nhds (lt_add_one x))
  have hr := isPreconnected_univ.intermediate_value_Ioo
    (l₁ := Filter.atBot) (l₂ := Filter.atTop) (by simp) (by simp) hc.continuousOn
    (tendsto_cdf_atBot (gaussianReal 0 1)) (tendsto_cdf_atTop (gaussianReal 0 1)) hp
  simpa only [Set.mem_image, Set.mem_univ, true_and] using hr

private theorem log_likelihoodRatio (d k : ℝ) :
    Real.log (likelihoodRatio d k) = criterionLocation d k * d := by
  have hc : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 := by positivity
  unfold likelihoodRatio
  rw [Real.log_div (ne_of_gt (gaussianPDFReal_pos 0 1 (k - d) one_ne_zero))
    (ne_of_gt (gaussianPDFReal_pos 0 1 k one_ne_zero))]
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  rw [Real.log_mul hc (Real.exp_ne_zero _), Real.log_mul hc (Real.exp_ne_zero _),
    Real.log_exp, Real.log_exp]
  unfold criterionLocation
  ring

/-- In the equal-variance Gaussian yes/no model with arbitrary real sensitivity `d` and
criterion `k` (the signal law has mean `d` and standard deviation one, as in `hitRate d 1 k`),
the actual hit and false-alarm probabilities are `Φ(d - k)` and `Φ(-k)`.
Every pair of interior rates uniquely determines both parameters. Their normal quantiles
recover sensitivity and criterion location, and the logarithmic density ratio equals both
`c * d` and half the difference of squared quantiles. With sensitivity fixed, the quantiles
lie on a line of slope one: changing the criterion preserves recovered sensitivity and
changes criterion location by exactly the criterion displacement. Inverse-CDF recovery
applies only to rates strictly between zero and one.

Source: H. Stanislaw and N. Todorov, "Calculation of signal detection theory measures",
Behavior Research Methods, Instruments, & Computers 31(1) (1999), 137–149, equal-variance
model p. 138, Equation 1, Equations 5–6 and criterion formula pp. 141–142, and z-space ROC
slope p. 143, https://pubmed.ncbi.nlm.nih.gov/10495845/. -/
public theorem sensitivity_responseBias :
    (∀ d k : ℝ,
      let H := hitRate d 1 k
      let F := falseAlarmRate k
      H = BerryEsseenModel.normalCDF (d - k) ∧
      F = BerryEsseenModel.normalCDF (-k) ∧
      H ∈ Set.Ioo 0 1 ∧ F ∈ Set.Ioo 0 1 ∧
      d = normalScore H - normalScore F ∧
      criterionLocation d k = -(normalScore H + normalScore F) / 2 ∧
      0 < likelihoodRatio d k ∧
      Real.log (likelihoodRatio d k) = criterionLocation d k * d ∧
      Real.log (likelihoodRatio d k) = (normalScore F ^ 2 - normalScore H ^ 2) / 2 ∧
      normalScore H = normalScore F + d) ∧
    (∀ H F : ℝ, H ∈ Set.Ioo 0 1 → F ∈ Set.Ioo 0 1 →
      ∃! p : ℝ × ℝ, hitRate p.1 1 p.2 = H ∧ falseAlarmRate p.2 = F) ∧
    (∀ d k₁ k₂ : ℝ,
      normalScore (hitRate d 1 k₁) - normalScore (falseAlarmRate k₁) =
        normalScore (hitRate d 1 k₂) - normalScore (falseAlarmRate k₂) ∧
      criterionLocation d k₂ - criterionLocation d k₁ = k₂ - k₁ ∧
      (criterionLocation d k₁ = criterionLocation d k₂ ↔ k₁ = k₂))
    := by
  refine ⟨?_, ?_, ?_⟩
  · intro d k
    obtain ⟨_, hF, hH, hFi, hHi, hzF, hzH, _⟩ :=
      (WantedExt.Biology.LinearZROCWanted.linear_zROC d 1 (by norm_num)).1 k
    simp only [div_one] at hH hzH
    refine ⟨hH, hF, hHi, hFi, ?_, ?_,
      div_pos (gaussianPDFReal_pos 0 1 (k - d) one_ne_zero)
        (gaussianPDFReal_pos 0 1 k one_ne_zero), log_likelihoodRatio d k, ?_, ?_⟩
    · rw [hzH, hzF]
      ring
    · rw [hzH, hzF]
      unfold criterionLocation
      ring
    · rw [log_likelihoodRatio, hzH, hzF]
      unfold criterionLocation
      ring
    · rw [hzH, hzF]
      ring
  · intro H F hH hF
    have hHC : BerryEsseenModel.normalCDF (normalScore H) = H :=
      Function.invFun_eq (normalCDF_range H hH)
    have hFC : BerryEsseenModel.normalCDF (normalScore F) = F :=
      Function.invFun_eq (normalCDF_range F hF)
    refine ⟨(normalScore H - normalScore F, -normalScore F), ?_, ?_⟩
    · obtain ⟨_, hFR, hHR, _⟩ :=
        (WantedExt.Biology.LinearZROCWanted.linear_zROC
          (normalScore H - normalScore F) 1 (by norm_num)).1 (-normalScore F)
      constructor
      · simp only [div_one, sub_neg_eq_add, sub_add_cancel] at hHR
        exact hHR.trans hHC
      · simp only [neg_neg] at hFR
        exact hFR.trans hFC
    · rintro ⟨d, k⟩ ⟨hHR, hFR⟩
      obtain ⟨_, _, _, _, _, hzF, hzH, _⟩ :=
        (WantedExt.Biology.LinearZROCWanted.linear_zROC d 1 (by norm_num)).1 k
      rw [hFR] at hzF
      rw [hHR, div_one] at hzH
      apply Prod.ext <;> dsimp <;> linarith
  · intro d k₁ k₂
    obtain ⟨_, _, _, _, _, hzF₁, hzH₁, _⟩ :=
      (WantedExt.Biology.LinearZROCWanted.linear_zROC d 1 (by norm_num)).1 k₁
    obtain ⟨_, _, _, _, _, hzF₂, hzH₂, _⟩ :=
      (WantedExt.Biology.LinearZROCWanted.linear_zROC d 1 (by norm_num)).1 k₂
    simp only [div_one] at hzH₁ hzH₂
    refine ⟨?_, ?_, ?_⟩
    · rw [hzH₁, hzF₁, hzH₂, hzF₂]
      ring
    · unfold criterionLocation
      ring
    · unfold criterionLocation
      constructor <;> intro h <;> linarith

end WantedExt.Biology.GaussianSignalDetectionWanted
