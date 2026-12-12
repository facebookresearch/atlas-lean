/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.AdmixtureSelectionScan
import Domains.Biology.StatisticalGenetics.RareVariantInference.GenomicControlInflationFactor
import MathlibExt.Probability.Distributions.ChiSquareCriticalValue
import MathlibExt.Probability.Distributions.ChiSquareMedian
import Mathlib.Tactic.NormNum

/-! # Tests for the admixture-constrained likelihood-ratio test for selection -/

noncomputable section

open MeasureTheory ProbabilityTheory
open Domains.Biology.StatisticalGenetics.ReadGenotypeLikelihood
open Domains.Biology.StatisticalGenetics.AdmixtureSelectionScan
open Domains.Biology.StatisticalGenetics.GenomicControlInflationFactor (medianRatio)
open scoped unitInterval

namespace DomainsTest.Biology.StatisticalGenetics.AdmixtureSelectionScan

private def quarter : I := ⟨1 / 4, by constructor <;> norm_num⟩

-- One called diploid carrying one reference allele, and no read-only individual: at the
-- frequency `1/2` the likelihood is `B(1, 2, 1/2) = 1/2`, for every read error.
private def oneHet : SiteData := ⟨1, 1, 0, Fin.elim0, Fin.elim0⟩

example (ε : I) : siteLikelihood ε oneHet half = 1 / 2 := by
  norm_num [siteLikelihood, oneHet, observedLaw_likelihood, binomial_real_singleton, half]

-- Three reference alleles cannot come from one diploid: the data are infeasible and have
-- likelihood `0` at every frequency.
private def tooMany : SiteData := ⟨1, 3, 0, Fin.elim0, Fin.elim0⟩

example : ¬tooMany.Feasible := by simp [SiteData.Feasible, tooMany]

example (ε p : I) : siteLikelihood ε tooMany p = 0 :=
  siteLikelihood_eq_zero_of_not_feasible ε (by simp [SiteData.Feasible, tooMany]) p

-- One present-day population, an even mixture of two ancient ones. Ancient frequencies `0` and
-- `1` predict the present-day frequency `1/2`, not `1/4`.
private def evenMix : Matrix (Fin 1) (Fin 2) ℝ := fun _ _ => 1 / 2

example : ((![0, 1], ![half]) : (Fin 2 → I) × (Fin 1 → I)) ∈ admixtureNull evenMix := by
  intro i
  simp [evenMix, half, Fin.sum_univ_two]

example : ((![0, 1], ![quarter]) : (Fin 2 → I) × (Fin 1 → I)) ∉ admixtureNull evenMix := by
  intro h
  have := h 0
  norm_num [evenMix, quarter, Fin.sum_univ_two] at this

-- The mixture matrix has rows summing to one, so the statistic is nonnegative for all data.
example (ε : I) (Danc : Fin 2 → SiteData) (Dmod : Fin 1 → SiteData) :
    0 ≤ admixtureLRTStatistic ε evenMix Danc Dmod :=
  admixtureLRTStatistic_nonneg ε (fun _ => by norm_num [evenMix, Fin.sum_univ_two]) Danc Dmod

-- With no present-day population the null hypothesis constrains nothing, and `Λ = 0`.
example (ε : I) (C : Matrix (Fin 0) (Fin 2) ℝ) (Danc : Fin 2 → SiteData)
    (Dmod : Fin 0 → SiteData) : admixtureLRTStatistic ε C Danc Dmod = 0 := by
  have h : admixtureNull C = Set.univ := Set.eq_univ_of_forall fun q i => i.elim0
  rw [admixtureLRTStatistic, h, Set.image_univ, sub_self, mul_zero]

-- Genomic control divides by the median of the reference statistics over the median of `χ²_A`;
-- with no reference SNP the factor is `0`.
example (A : ℕ) (Λ : ℕ → ℝ) : genomicControlFactor A ∅ Λ = 0 := by
  simp [genomicControlFactor, Multiset.midpointMedian]

-- Doubling every statistic doubles the factor.
example (A : ℕ) (S : Finset ℕ) (Λ : ℕ → ℝ) :
    genomicControlFactor A S (fun s => 2 * Λ s) = 2 * genomicControlFactor A S Λ := by
  have : S.val.map (fun s => 2 * Λ s) = (S.val.map Λ).map (2 * ·) := by
    rw [Multiset.map_map]
    rfl
  rw [genomicControlFactor, genomicControlFactor, this, Multiset.midpointMedian_map_mul,
    mul_div_assoc]

-- A nonzero factor corrects the reference statistics to the median of `χ²_A`.
example (A : ℕ) (S : Finset ℕ) (Λ : ℕ → ℝ) (h : genomicControlFactor A S Λ ≠ 0) :
    (S.val.map fun s => Λ s / genomicControlFactor A S Λ).midpointMedian =
      cdfQuantile (chiSquareMeasure A) (1 / 2) :=
  midpointMedian_div_genomicControlFactor A S Λ h

-- With one degree of freedom the factor is the median ratio of the `χ²₁` genomic control.
example {ι : Type*} (S : Finset ι) (Λ : ι → ℝ) :
    genomicControlFactor 1 S Λ = medianRatio S Λ := by
  rw [genomicControlFactor, medianRatio,
    isMedian_chiSquareMeasure_one_iff.1 (isMedian_chiSquareMeasure_cdfQuantile_half one_pos)]

-- With two present-day populations the corrected p-value is `exp (-(Λ_s / λ) / 2)`.
example {B : ℕ} (ε : I) (C : Matrix (Fin 2) (Fin B) ℝ) {ι : Type*}
    (D : ι → (Fin B → SiteData) × (Fin 2 → SiteData)) (S : Finset ι) (s : ι)
    (h : 0 ≤ admixtureLRTStatistic ε C (D s).1 (D s).2 /
      genomicControlFactor 2 S fun s' => admixtureLRTStatistic ε C (D s').1 (D s').2) :
    admixtureScanPValue ε C D S s = Real.exp (-((admixtureLRTStatistic ε C (D s).1 (D s).2 /
      genomicControlFactor 2 S fun s' => admixtureLRTStatistic ε C (D s').1 (D s').2) / 2)) := by
  rw [admixtureScanPValue, chiSquareSurvival_two h, ENNReal.toReal_ofReal (Real.exp_pos _).le]

end DomainsTest.Biology.StatisticalGenetics.AdmixtureSelectionScan
