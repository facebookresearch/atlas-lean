/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.RischRecurrenceLogAdditive

import Mathlib.Tactic.NormNum

/-!
# Tests for the familial relative risk explained under a log-additive model

* The one-shared-allele part of `ibdPairLaw` is the law of the genotypes `a + b` and `a + c` of
  independent alleles `a`, `b`, `c`, and the full-sibling law is a pair law.
* At `p = 1/2` and `e^β = 2`, the locus ratio is `10/9` for a parent and child and `361/324` for
  full siblings; with no effect, `β = 0`, it is `1`.
* The main theorem applies to two loci with `p = 1/2`, `e^β = 2` and baseline risk `1/4`, whose
  familial relative risk for a parent and child is `(10/9)² = 100/81`, and to an estimate taking
  the values `β ± τ` with probability `1/2` each, for which `β̂² - τ²` has mean `β²`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
open WantedExt.Biology.StatisticalGenetics.RischRecurrenceWanted
open MathlibExt.Biology.StatisticalGenetics.PearsonLimit
open Domains.Biology.StatisticalGenetics.RischRecurrenceLogAdditive

namespace DomainsTest.Biology.StatisticalGenetics.RischRecurrenceLogAdditive

/-- The law of one allele: the counted allele `1` with probability `p`. -/
private def alleleProb (p : ℝ) (a : Fin 2) : ℝ := if a = 1 then p else 1 - p

/-- Given one shared allele, the genotypes are `a + b` and `a + c` for independent alleles. -/
example (p : ℝ) (g h : Fin 3) :
    ibdPairLaw 0 1 0 p g h = ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
      if (a : ℕ) + b = g ∧ (a : ℕ) + c = h then alleleProb p a * alleleProb p b * alleleProb p c
      else 0 := by
  fin_cases g <;> fin_cases h <;>
    simp [ibdPairLaw, alleleProb, Fin.sum_univ_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;>
    ring

/-- The genotype law of full siblings is a pair law. -/
example (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    IsPairLaw (hweProb p) (ibdPairLaw (1 / 4) (1 / 2) (1 / 4) p) :=
  isPairLaw_ibdPairLaw (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp₀ hp₁

private theorem exp_log_two : Real.exp (Real.log 2) = 2 := Real.exp_log two_pos

/-- A parent and child at `p = 1/2`, `e^β = 2`: `r = (5/2) / (3/2)² = 10/9`. -/
example : logAdditiveRecurrenceRatio 0 1 0 (1 / 2) (Real.log 2) = 10 / 9 := by
  rw [logAdditiveRecurrenceRatio_eq (by rw [exp_log_two]; norm_num), exp_log_two]
  norm_num

/-- Full siblings at `p = 1/2`, `e^β = 2`: `1/4 + (1/2) · (10/9) + (1/4) · (10/9)² = 361/324`. -/
example : logAdditiveRecurrenceRatio (1 / 4) (1 / 2) (1 / 4) (1 / 2) (Real.log 2) = 361 / 324 := by
  rw [logAdditiveRecurrenceRatio_eq (by rw [exp_log_two]; norm_num), exp_log_two]
  norm_num

/-- With no effect the locus ratio is `1`. -/
example (k₀ k₁ k₂ p : ℝ) (hk : k₀ + k₁ + k₂ = 1) : logAdditiveRecurrenceRatio k₀ k₁ k₂ p 0 = 1 := by
  rw [logAdditiveRecurrenceRatio_eq (by simp)]
  simpa using hk

/-- The estimate taking the values `β + τ` and `β - τ` with probability `1/2` each. -/
private noncomputable def twoPoint : Measure Bool :=
  (2⁻¹ : NNReal) • Measure.dirac true + (2⁻¹ : NNReal) • Measure.dirac false

private local instance : IsProbabilityMeasure twoPoint :=
  ⟨by
    simp only [twoPoint, add_apply, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul,
      mul_one]
    have h : (2⁻¹ + 2⁻¹ : NNReal) = 1 := NNReal.eq (by push_cast; norm_num)
    rw [← ENNReal.coe_add, h, ENNReal.coe_one]⟩

private theorem integral_twoPoint (f : Bool → ℝ) :
    ∫ ω, f ω ∂twoPoint = (f true + f false) / 2 := by
  rw [twoPoint, integral_add_measure .of_finite .of_finite, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, integral_dirac, integral_dirac]
  simp only [NNReal.smul_def, NNReal.coe_inv, NNReal.coe_ofNat, smul_eq_mul]
  ring

private def twoPointEstimate (β τ : ℝ) (ω : Bool) : ℝ := if ω then β + τ else β - τ

private theorem twoPointEstimate_mean (β τ : ℝ) : twoPoint[twoPointEstimate β τ] = β := by
  rw [integral_twoPoint]
  simp only [twoPointEstimate, ↓reduceIte, Bool.false_eq_true]
  ring

private theorem twoPointEstimate_variance (β τ : ℝ) :
    variance (twoPointEstimate β τ) twoPoint = τ ^ 2 := by
  rw [variance_eq_sub .of_discrete, twoPointEstimate_mean, integral_twoPoint]
  simp [twoPointEstimate]
  ring

/-- The theorem at two loci with `p = 1/2`, `e^β = 2`, baseline risk `1/4` and a parent and
child: the familial relative risk of the loci is `(10/9)² = 100/81`, and the two-point estimates
`β ± τ` have `β̂² - τ²` of mean `β²`. -/
example (τ : Fin 2 → ℝ) :
    recurrenceRatio (fun g : Fin 2 → Fin 3 => ∏ i, hweProb (1 / 2) (g i))
        (fun g h : Fin 2 → Fin 3 => ∏ i, ibdPairLaw 0 1 0 (1 / 2) (g i) (h i))
        (fun g => ∏ i, 1 / 4 * Real.exp (Real.log 2 * (g i : ℕ))) = 100 / 81 ∧
      ∀ i, twoPoint[fun ω => twoPointEstimate (Real.log 2) (τ i) ω ^ 2 - τ i ^ 2] =
        Real.log 2 ^ 2 := by
  have hf : ∀ (_ : Fin 2) (g : Fin 3), 1 / 4 * Real.exp (Real.log 2 * (g : ℕ)) ≤ 1 := by
    intro _ g
    rw [mul_comm (Real.log 2), Real.exp_nat_mul, exp_log_two]
    fin_cases g <;> norm_num
  obtain ⟨h1, -, h3, -⟩ := familialRelativeRisk_explained_logAdditive (p := fun _ => 1 / 2)
    (β := fun _ => Real.log 2) (c := fun _ => 1 / 4) (k₀ := 0) (k₁ := 1) (k₂ := 0)
    (μ := twoPoint) (βhat := fun i => twoPointEstimate (Real.log 2) (τ i)) (τ := τ)
    le_rfl zero_le_one le_rfl (by norm_num) (by norm_num) (fun _ => by norm_num)
    (fun _ => by norm_num) (fun _ => by norm_num) hf (fun _ => .of_discrete)
    (fun i => twoPointEstimate_mean _ (τ i)) (fun i => twoPointEstimate_variance _ (τ i)) 2
  refine ⟨?_, h3⟩
  rw [h1, Fin.prod_univ_two, logAdditiveRecurrenceRatio_eq (by rw [exp_log_two]; norm_num),
    exp_log_two]
  norm_num

end DomainsTest.Biology.StatisticalGenetics.RischRecurrenceLogAdditive
