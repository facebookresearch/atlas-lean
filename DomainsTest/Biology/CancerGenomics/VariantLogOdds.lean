/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.VariantLogOdds
import Mathlib.Algebra.BigOperators.Fin

/-!
# Checks for tumor variant log-odds

All observations here are synthetic single-site labels. The examples distinguish the
four-outcome observation law from the binary worst-case law used for sensitivity.
-/

namespace Domains.Biology.CancerGenomics.VariantLogOdds.Tests

open Domains.Biology.StatisticalGenetics.ReadMixtureContamination (Site phredErrorProb)
open MathlibExt.Biology.CancerGenomics.DetectionPower (upperTail binomPmf)
open scoped NNReal unitInterval

noncomputable section

private abbrev site (n : ℕ) (q : Fin n → ℝ≥0) : Site := ⟨0, 1, by decide, n, q⟩
private abbrev quarter : I := ⟨1 / 4, by constructor <;> norm_num⟩

private theorem error_ten : phredErrorProb 10 = 1 / 10 := by
  norm_num [phredErrorProb, Real.rpow_neg_one]

private theorem error_twenty : phredErrorProb 20 = 1 / 100 := by
  rw [phredErrorProb, show -((20 : ℝ≥0) : ℝ) / 10 = ((-2 : ℤ) : ℝ) by norm_num,
    Real.rpow_intCast]
  norm_num

-- All four labels, including the two separate wrong labels.
example : ∀ b : Fin 4, callMass (site 1 (fun _ ↦ 10)) quarter 0 b =
    ![(41 / 60 : ℝ), 1 / 4, 1 / 30, 1 / 30] b := by
  intro b
  fin_cases b <;> norm_num [callMass_eq, site, quarter, error_ten, Matrix.cons_val_succ]

-- Quality varies by observation: a reference at Q=10 and an alternate at Q=20.
-- Their masses at f=1/4 are 41/60 and 1/4, while the null masses are 9/10 and 1/300.
private abbrev mixed := site 2 ![10, 20]
private abbrev calls : Fin 2 → Fin 4 := ![0, 1]

/-- Two different qualities give the likelihood ratio `1025/18` for a mixed observation. -/
public theorem two_quality_score :
    tumorLOD ⟨0, 1, by decide, 2, ![10, 20]⟩ ⟨1 / 4, by constructor <;> norm_num⟩ ![0, 1] =
      some (Real.logb 10 (1025 / 18) : ℝ) := by
  change tumorLOD mixed quarter calls = _
  have product (f : I) : likelihood mixed f calls =
      callMass mixed f (0 : Fin 2) 0 * callMass mixed f (1 : Fin 2) 1 :=
    Fin.prod_univ_two _
  norm_num [tumorLOD, logEvidence, product, mixed, site, callMass_eq, quarter, error_ten,
    error_twenty]

-- At depth zero even unequal fractions have equal likelihood. No plug-in estimate is needed.
example (f c : I) : tumorLOD (site 0 Fin.elim0) f Fin.elim0 c = some (0 : EReal) := by
  simp [tumorLOD, logEvidence, likelihood, site]

-- With no chance of a correct call (Q=0), zero likelihoods give extremes, not finite zero.
example : tumorLOD (site 1 (fun _ ↦ 0)) 1 (fun _ ↦ 0) = some ⊤ ∧
    tumorLOD (site 1 (fun _ ↦ 0)) 1 (fun _ ↦ 1) = some ⊥ ∧
    tumorLOD (site 1 (fun _ ↦ 0)) 0 (fun _ ↦ 0) = none := by
  norm_num [tumorLOD, likelihood, logEvidence, callMass_eq, site, phredErrorProb]

-- A nonzero null fraction changes the ratio. At Q=10 an alternate has mass 9/10 at f=1
-- and 1/4 at the baseline f=1/4. Reversing numerator and denominator changes the sign.
example : tumorLOD (site 1 (fun _ ↦ 10)) 1 (fun _ ↦ 1) quarter =
    some (Real.logb 10 (18 / 5) : ℝ) := by
  norm_num [tumorLOD, likelihood, logEvidence, callMass_eq, site, error_ten, quarter]

example : (plugInFraction (![0, 2, 1, 0] : Fin 4 → Fin 4) 2 (by decide) : ℝ) = 1 / 4 := by
  have hc : (Finset.univ.filter fun i : Fin 4 ↦ (![0, 2, 1, 0] : Fin 4 → Fin 4) i = 2).card =
      1 := by decide +kernel
  simp [plugInFraction, countFraction, hc]

-- The binary worst-case call probability is 3/10, rather than the four-label mass 1/4.
example : (worstCaseAltRate quarter 10 : ℝ) = 3 / 10 := by
  norm_num [worstCaseAltRate, quarter, error_ten]

private theorem count_zero : countLOD 2 (by decide) 10 0 = some (0 : EReal) := by
  norm_num [countLOD, tumorLOD, logEvidence, likelihood, countFraction, callMass_eq,
    Fin.prod_univ_two, error_ten]

private theorem count_one : countLOD 2 (by decide) 10 1 =
    some (Real.logb 10 (196 / 27) : ℝ) := by
  let obs : Fin 2 → Fin 4 := fun i ↦ if i.val < 1 then 1 else 0
  change logEvidence ⟨likelihood (site 2 (fun _ ↦ 10))
    (countFraction 2 1 (by decide) (by decide)) obs, likelihood_nonneg ..⟩
    ⟨likelihood (site 2 (fun _ ↦ 10)) 0 obs, likelihood_nonneg ..⟩ = _
  have product (f : I) : likelihood (site 2 (fun _ ↦ 10)) f obs =
      callMass (site 2 (fun _ ↦ 10)) f 0 1 * callMass (site 2 (fun _ ↦ 10)) f 1 0 :=
    Fin.prod_univ_two _
  norm_num [logEvidence, product, countFraction, callMass_eq, site, error_ten]

-- With two Q=10 observations, count zero fails and count one passes at θ=log₁₀2.
private theorem cutoff_one : firstPassingCount 2 (by decide) 10 (Real.logb 10 2) = 1 := by
  have hzero : ¬ firstPassingCount 2 (by decide) 10 (Real.logb 10 2) ≤ 0 := by
    intro h
    obtain ⟨y, hy, v, hv, hpass⟩ := (firstPassingCount_le_iff 2 (by decide) 10 _ 0).mp h
    have : y = 0 := Fin.ext (Nat.le_zero.mp hy)
    subst y
    rw [count_zero] at hv
    obtain rfl : (0 : EReal) = v := Option.mem_some_iff.mp hv
    have hpos : (0 : ℝ) < Real.logb 10 2 := Real.logb_pos (by norm_num) (by norm_num)
    exact (not_le.mpr hpos) (by exact_mod_cast hpass)
  have hone := (firstPassingCount_le_iff 2 (by decide) 10 (Real.logb 10 2) 1).mpr
    ⟨1, le_rfl, _, (by rw [count_one]; exact Option.mem_some_self _),
      EReal.coe_le_coe_iff.mpr (Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num))⟩
  change firstPassingCount 2 _ 10 (Real.logb 10 2) ≤ 1 at hone
  omega

example : sensitivity 2 (by decide) 10 (Real.logb 10 2) quarter = 51 / 100 := by
  rw [sensitivity, cutoff_one]
  norm_num [upperTail, binomPmf, worstCaseAltRate, quarter, error_ten, Finset.sum_Ico_succ_top]

-- One alternate at Q=10 gives ratio 27. Only the matching non-reference label has positive
-- plug-in score. In particular the maximum does not just take the first candidate.
example : ((Real.logb 10 27 : ℝ) : WithBot EReal) ≤
    (bestPlugInLOD 0 (fun _ : Fin 1 ↦ 10) (fun _ ↦ 2) (by decide) : WithBot EReal) := by
  apply (le_bestPlugInLOD_iff ..).2
  refine ⟨2, by decide, ?_⟩
  norm_num [tumorLOD, logEvidence, plugInFraction, countFraction, likelihood, callMass_eq,
    error_ten, Fin.prod_univ_one]
  exact le_rfl

-- At depth one the highest possible Q=10 ratio is 27, below 100. There is no passing
-- count; the sentinel is two and sensitivity is zero, even if the true fraction is one.
private theorem no_pass : firstPassingCount 1 (by decide) 10 (Real.logb 10 100) = 2 := by
  apply firstPassingCount_of_no_pass
  intro y v hv
  fin_cases y <;>
    norm_num [countLOD, tumorLOD, countFraction, logEvidence, likelihood, callMass_eq,
      error_ten, Fin.prod_univ_one] at hv
  · subst v
    exact fun h ↦ (not_le.mpr (Real.logb_pos (by norm_num : (1 : ℝ) < 10)
      (by norm_num : (1 : ℝ) < 100))) (by exact_mod_cast h)
  · subst v
    exact fun h ↦ (not_le.mpr (Real.logb_lt_logb (by norm_num : (1 : ℝ) < 10)
      (by norm_num : (0 : ℝ) < 27) (by norm_num : (27 : ℝ) < 100))) (by exact_mod_cast h)

example : sensitivity 1 (by decide) 10 (Real.logb 10 100) 1 = 0 := by
  rw [sensitivity, no_pass]
  exact MathlibExt.Biology.CancerGenomics.DetectionPower.upperTail_eq_zero _ (by decide)

/-! A positive quality with error probability 9/10 separates the two events at depth two. -/

private def lowQuality : ℝ≥0 := ⟨-10 * Real.logb 10 (9 / 10), by
  have h := Real.logb_neg (by norm_num : (1 : ℝ) < 10) (by norm_num : (0 : ℝ) < 9 / 10)
    (by norm_num : (9 / 10 : ℝ) < 1)
  linarith⟩

private theorem lowQuality_error : phredErrorProb lowQuality = 9 / 10 := by
  change (10 : ℝ) ^ (-(-10 * Real.logb 10 (9 / 10)) / 10) = 9 / 10
  rw [show -(-10 * Real.logb 10 (9 / 10)) / 10 = Real.logb 10 (9 / 10) by ring]
  exact Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)

private abbrev threshold := Real.logb 10 (5 / 4)
private abbrev half : I := ⟨1 / 2, by constructor <;> norm_num⟩

private theorem lowQuality_scores (x : Fin 3) : countLOD 2 (by decide) lowQuality x =
    some (Real.logb 10 ((![1, 4 / 3, 1 / 9] : Fin 3 → ℝ) x) : ℝ) := by
  let obs : Fin 2 → Fin 4 := fun i ↦ if i.val < x.val then 1 else 0
  let s := site 2 (fun _ ↦ lowQuality)
  have product (f : I) : likelihood s f obs = callMass s f (0 : Fin 2) (obs 0) *
      callMass s f (1 : Fin 2) (obs 1) := Fin.prod_univ_two _
  change tumorLOD s (countFraction 2 x (by decide) (Nat.le_of_lt_succ x.isLt)) obs = _
  simp only [tumorLOD, logEvidence, product, callMass_eq, s, site, lowQuality_error, obs,
    countFraction]
  fin_cases x <;> norm_num

private theorem lowQuality_passes (x : Fin 3) :
    x ∈ passingCounts 2 (by decide) lowQuality threshold ↔ x = 1 := by
  let ratios : Fin 3 → ℝ := ![1, 4 / 3, 1 / 9]
  have hpass : x ∈ passingCounts 2 (by decide) lowQuality threshold ↔
      5 / 4 ≤ ratios x := by
    have hpos : 0 < ratios x := by fin_cases x <;> norm_num [ratios]
    rw [← Real.logb_le_logb (by norm_num : (1 : ℝ) < 10) (by norm_num) hpos]
    change (∃ v ∈ countLOD 2 _ lowQuality x, (threshold : EReal) ≤ v) ↔ _
    rw [lowQuality_scores]
    constructor
    · rintro ⟨v, hv, h⟩
      obtain rfl := Option.mem_some_iff.mp hv
      exact EReal.coe_le_coe_iff.mp h
    · intro h
      exact ⟨_, Option.mem_some_self _, EReal.coe_le_coe_iff.mpr h⟩
  rw [hpass]
  fin_cases x <;> norm_num [ratios]

private theorem lowQuality_cutoff : firstPassingCount 2 (by decide) lowQuality threshold = 1 := by
  have h (x : Fin 3) : firstPassingCount 2 (by decide) lowQuality threshold ≤ x.val ↔
      (1 : Fin 3) ≤ x := by
    rw [firstPassingCount_le_iff]
    change (∃ y : Fin 3, y ≤ x ∧ y ∈ passingCounts 2 _ lowQuality threshold) ↔ _
    simp [lowQuality_passes]
  have h₀ := (h 0).not.mpr (by decide : ¬ (1 : Fin 3) ≤ 0)
  have h₁ := (h 1).mpr le_rfl
  change ¬ firstPassingCount 2 _ lowQuality threshold ≤ 0 at h₀
  change firstPassingCount 2 _ lowQuality threshold ≤ 1 at h₁
  omega

-- The actual pass probability sums only the mass of count one; the tail includes count two.
-- Both use the same binomial law at the same true fraction and positive Phred quality.
open scoped Classical in
private theorem lowQuality_tail_vs_pass :
    0 < lowQuality ∧ sensitivity 2 (by decide) lowQuality threshold half = 3 / 4 ∧
    (∑ x : Fin 3, if x ∈ passingCounts 2 (by decide) lowQuality threshold then
      binomPmf 2 (worstCaseAltRate half lowQuality) x else 0) = 1 / 2 := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · change 0 < -10 * Real.logb 10 (9 / 10)
    exact mul_pos_of_neg_of_neg (by norm_num) (Real.logb_neg (by norm_num) (by norm_num)
      (by norm_num))
  · rw [sensitivity, lowQuality_cutoff]
    norm_num [upperTail, binomPmf, worstCaseAltRate, half, lowQuality_error,
      Finset.sum_Ico_succ_top]
  · simp only [lowQuality_passes, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num [binomPmf, worstCaseAltRate, half, lowQuality_error]

end

end Domains.Biology.CancerGenomics.VariantLogOdds.Tests
