/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.AssociationTests.FixedEffectsMetaAnalysis
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for fixed-effects meta-analysis

Concrete two-study cases exercise the likelihood identities, including a zero maximizing mean,
and positive heterogeneity with equal variances. A Gaussian-model corollary computes the exact
null statistic for unequal variances. The counterexample checks the reversed p-value ordering.

## References

* B. Han and E. Eskin, "Random-effects model aimed at discovering associations in
  meta-analysis of genome-wide association studies", Am. J. Hum. Genet. 88 (2011), 586–598,
  Material and Methods, "FE Approach", "RE Approach", and "RE Assumes Heterogeneity under the
  Null Hypothesis", Equations (3)–(5), https://doi.org/10.1016/j.ajhg.2011.04.014.
-/

namespace DomainsTest.Biology.StatisticalGenetics.AssociationTests.FixedEffectsMetaAnalysis

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.FixedEffectsMetaAnalysisWanted
open WantedExt.Probability.Statistics.DerSimonianLairdWanted

example :
    pooledEstimate ![1, 4] 0 ![1, 3] = 7 / 5 ∧
      standardError ![1, 4] 0 = (Real.sqrt (5 / 4))⁻¹ ∧
      zStatistic ![1, 4] 0 ![1, 3] ^ 2 = 49 / 20 ∧
      -2 * Real.log (likelihoodRatio ![1, 4] 0 ![1, 3]) = 49 / 20 ∧
      gaussianLikelihood ![1, 4] 0 ![1, 3] 3 ≤
        gaussianLikelihood ![1, 4] 0 ![1, 3] (7 / 5) := by
  have hv (i : Fin 2) : 0 < (![1, 4] : Fin 2 → ℝ) i := by fin_cases i <;> norm_num
  obtain ⟨hp, he, hz, hmax, _, hlog, hres⟩ :=
    (fixedEffects_likelihoodRatio.{0} 2 (by decide) ![1, 4] hv ![1, 3]).1 0 le_rfl
  have hp' : pooledEstimate ![1, 4] 0 ![1, 3] = 7 / 5 := by
    norm_num [Fin.sum_univ_two] at hp
    exact hp
  have hz' : zStatistic ![1, 4] 0 ![1, 3] ^ 2 = 49 / 20 := by
    have heq : zStatistic ![1, 4] 0 ![1, 3] = (7 / 4) / Real.sqrt (5 / 4) := by
      rw [hz]
      congr 1 <;> norm_num [Fin.sum_univ_two]
    rw [heq, div_pow, Real.sq_sqrt (by norm_num : 0 ≤ (5 / 4 : ℝ))]
    norm_num
  refine ⟨hp', ?_, hz', hlog.trans (hres.trans hz'), ?_⟩
  · rw [he]
    congr 2
    norm_num [Fin.sum_univ_two]
  · rw [← hp']
    exact hmax (Set.mem_univ (3 : ℝ))

example :
    sSup (gaussianLikelihood ![1, 4] 0 ![1, -4] '' {m : ℝ | m ≠ 0}) =
      gaussianLikelihood ![1, 4] 0 ![1, -4] 0 ∧
      -2 * Real.log (likelihoodRatio ![1, 4] 0 ![1, -4]) = 0 := by
  have hv (i : Fin 2) : 0 < (![1, 4] : Fin 2 → ℝ) i := by fin_cases i <;> norm_num
  have h := fixedEffects_likelihoodRatio.{0} 2 (by decide) ![1, 4] hv ![1, -4]
  have hp : pooledEstimate ![1, 4] 0 ![1, -4] = 0 := by
    have hm := (h.1 0 le_rfl).1
    norm_num [Fin.sum_univ_two] at hm
    exact hm
  refine ⟨by simpa only [hp] using (h.1 0 le_rfl).2.2.2.2.1, ?_⟩
  rw [(h.1 0 le_rfl).2.2.2.2.2.1, (h.1 0 le_rfl).2.2.2.2.2.2, h.2.2.2.2.1]
  norm_num

example (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin 2 → Ω → ℝ)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 (Real.toNNReal ((![1, 4] : Fin 2 → ℝ) i))) P)
    (hind : iIndepFun X P) :
    HasLaw (fun ω => (X 0 ω + X 1 ω / 4) / Real.sqrt (5 / 4)) (gaussianReal 0 1) P := by
  have hv (i : Fin 2) : 0 < (![1, 4] : Fin 2 → ℝ) i := by fin_cases i <;> norm_num
  have h := fixedEffects_likelihoodRatio 2 (by decide) ![1, 4] hv ![1, 3]
  have he (ω : Ω) : (X 0 ω + X 1 ω / 4) / Real.sqrt (5 / 4) =
      zStatistic ![1, 4] 0 (fun i => X i ω) := by
    have hz := ((fixedEffects_likelihoodRatio.{0} 2 (by decide) ![1, 4] hv
      (fun i => X i ω)).1 0 le_rfl).2.2.1
    rw [hz]
    congr 1
    · norm_num [Fin.sum_univ_two, div_eq_mul_inv, mul_comm]
    · congr 1
      norm_num [Fin.sum_univ_two]
  exact (h.2.1 Ω P X 0 hlaw hind rfl).congr (Filter.Eventually.of_forall he)

example :
    pooledEstimate (fun _ : Fin 2 => 1) 1 ![1, 3] =
        pooledEstimate (fun _ : Fin 2 => 1) 0 ![1, 3] ∧
      standardError (fun _ : Fin 2 => 1) 0 ≤ standardError (fun _ : Fin 2 => 1) 1 ∧
      zStatistic (fun _ : Fin 2 => 1) 1 ![1, 3] ^ 2 ≤
        zStatistic (fun _ : Fin 2 => 1) 0 ![1, 3] ^ 2 ∧
      twoSidedPValue (zStatistic (fun _ : Fin 2 => 1) 0 ![1, 3]) ≤
        twoSidedPValue (zStatistic (fun _ : Fin 2 => 1) 1 ![1, 3]) ∧
      zStatistic (fun _ : Fin 2 => 1) 1 ![1, 3] ^ 2 = 4 ∧
      zStatistic (fun _ : Fin 2 => 1) 0 ![1, 3] ^ 2 = 8 ∧
      -2 * Real.log (likelihoodRatio (fun _ : Fin 2 => 1) 1 ![1, 3]) = 4 := by
  have h := fixedEffects_likelihoodRatio.{0} 2 (by decide) (fun _ => 1) (fun _ => one_pos) ![1, 3]
  obtain ⟨hp, he, hz, hprob⟩ := h.2.2.1 1 (by norm_num) ⟨1, fun _ => rfl⟩
  refine ⟨hp, he, hz, hprob, ?_, ?_, ?_⟩
  · rw [(h.1 1 (by norm_num)).2.2.1, div_pow, Real.sq_sqrt (by positivity)]
    norm_num [Fin.sum_univ_two]
  · rw [(h.1 0 le_rfl).2.2.1, div_pow, Real.sq_sqrt (by positivity)]
    norm_num [Fin.sum_univ_two]
  · rw [(h.1 1 (by norm_num)).2.2.2.2.2.1, (h.1 1 (by norm_num)).2.2.2.2.2.2,
      (h.1 1 (by norm_num)).2.2.1, div_pow, Real.sq_sqrt (by positivity)]
    norm_num [Fin.sum_univ_two]

example :
    pooledEstimate (fun _ : Fin 1 => 2) 3 (fun _ => 4) = 4 ∧
      standardError (fun _ : Fin 1 => 2) 0 ≤ standardError (fun _ : Fin 1 => 2) 3 ∧
      zStatistic (fun _ : Fin 1 => 2) 3 (fun _ => 4) ^ 2 ≤
        zStatistic (fun _ : Fin 1 => 2) 0 (fun _ => 4) ^ 2 := by
  have h := fixedEffects_likelihoodRatio.{0} 1 (by decide) (fun _ => 2) (fun _ => by norm_num)
    (fun _ => 4)
  have hc := h.2.2.1 3 (by norm_num) ⟨2, fun _ => rfl⟩
  refine ⟨?_, hc.2.1, hc.2.2.1⟩
  have hp := (h.1 3 (by norm_num)).1
  norm_num at hp
  exact hp

example :
    dlEstimator (![1, 4] : Fin 2 → ℝ) ![1, -4] = 10 ∧
      zStatistic ![1, 4] 0 ![1, -4] = 0 ∧
      zStatistic ![1, 4] 10 ![1, -4] ^ 2 = 18 / 77 ∧
      twoSidedPValue (zStatistic ![1, 4] 10 ![1, -4]) <
        twoSidedPValue (zStatistic ![1, 4] 0 ![1, -4]) := by
  have hv (i : Fin 2) : 0 < (![1, 4] : Fin 2 → ℝ) i := by fin_cases i <;> norm_num
  obtain ⟨hτ, hz, hzsq, hp⟩ :=
    (fixedEffects_likelihoodRatio.{0} 2 (by decide) ![1, 4] hv ![1, -4]).2.2.2
  exact ⟨hτ, hz, by simpa only [hτ] using hzsq, by simpa only [hτ] using hp⟩

end DomainsTest.Biology.StatisticalGenetics.AssociationTests.FixedEffectsMetaAnalysis
