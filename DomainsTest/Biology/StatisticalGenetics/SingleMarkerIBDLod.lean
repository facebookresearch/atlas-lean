/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.SingleMarkerIBDLod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests of single-marker IBD1 LOD scores

Tests of `WantedExt.Biology.SingleMarkerIBDLodWanted.singleMarkerIBDLod_specification`.
Most tests use allele frequencies `2/3` and `1/3` with error probability `1/10`.
The zero-likelihood and aggregation tests also use the error-free law `noErrors`;
the three-marker aggregation test additionally uses the exchanged allele law `otherAlleles`.
They cover frequency inversion, error patterns, genotype probabilities, both symmetries,
missing calls, positive likelihoods, zero IBD likelihood and aggregation over three markers.

Source: B. L. Browning and S. R. Browning, "Detecting identity by descent and estimating genotype
error rates in sequence data", The American Journal of Human Genetics 93 (2013), 840–851,
Material and Methods ("IBD LOD Score", "Analysis Allele Error Rate"), Table 1 and Appendix A,
https://doi.org/10.1016/j.ajhg.2013.09.014.
-/

namespace DomainsTest.Biology.SingleMarkerIBDLod

open WantedExt.Biology.SingleMarkerIBDLodWanted

private noncomputable def alleles : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (if b then 2 / 3 else 1 / 3)) (by
    rw [Fintype.sum_bool]
    change ENNReal.ofReal (2 / 3) + ENNReal.ofReal (1 / 3) = 1
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

private noncomputable def errors : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (if b then 1 / 10 else 9 / 10)) (by
    rw [Fintype.sum_bool]
    change ENNReal.ofReal (1 / 10) + ENNReal.ofReal (9 / 10) = 1
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

private noncomputable def otherAlleles : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (if b then 1 / 3 else 2 / 3)) (by
    rw [Fintype.sum_bool]
    change ENNReal.ofReal (1 / 3) + ENNReal.ofReal (2 / 3) = 1
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

private noncomputable def noErrors : PMF Bool := PMF.pure false

private theorem allele_frequencies :
    frequency alleles true = 2 / 3 ∧ frequency alleles false = 1 / 3 := by
  norm_num [frequency, alleles, PMF.ofFintype_apply]

private theorem error_frequency : frequency errors true = 1 / 10 := by
  norm_num [frequency, errors, PMF.ofFintype_apply]

private theorem model : ModelIdentities alleles errors :=
  singleMarkerIBDLod_specification.1 alleles errors

private noncomputable def lod : Score := Classical.choose singleMarkerIBDLod_specification.2

private theorem lod_laws : ScoreIdentities lod :=
  Classical.choose_spec singleMarkerIBDLod_specification.2

private abbrev aa : AlleleCalls := (some true, some true)
private abbrev ab : AlleleCalls := (some true, some false)
private abbrev bb : AlleleCalls := (some false, some false)
private abbrev missing : AlleleCalls := (some true, none)

example : 0 < frequency alleles true ∧ 0 < frequency alleles false ∧
    0 < frequency errors true ∧ frequency errors true < 1 := by
  norm_num [allele_frequencies.1, allele_frequencies.2, error_frequency]

private theorem observed_frequencies :
    frequency (observedAlleles alleles errors) true = 19 / 30 ∧
    frequency (observedAlleles alleles errors) false = 11 / 30 := by
  have hb := model.frequency_correction
  have hs :=
    (singleMarkerIBDLod_specification.1
      (observedAlleles alleles errors) errors).frequencies_sum
  rw [allele_frequencies.2, error_frequency] at hb
  constructor <;> linarith

example : 1 - 2 * frequency errors true = 4 / 5 ∧
    frequency alleles false =
      (frequency (observedAlleles alleles errors) false - frequency errors true) /
        (1 - 2 * frequency errors true) := by
  constructor
  · norm_num [error_frequency]
  · apply model.frequency_inverse
    norm_num [error_frequency]

example :
    (MathlibExt.Biology.PopulationGenetics.HardyWeinberg.iidGenotype
      (MathlibExt.Biology.PopulationGenetics.HardyWeinberg.iidGenotype errors)
      ((true, false), (true, false))).toReal = 81 / 10000 := by
  rw [model.error_pattern]
  norm_num [errorCount, patternWeight, error_frequency]

example : (errorFreeIBD alleles (.AA, .AA)).toReal = 8 / 27 ∧
    (errorFreeIBD alleles (.AA, .AB)).toReal = 4 / 27 ∧
    (errorFreeIBD alleles (.AB, .AB)).toReal = 2 / 9 ∧
    (errorFreeIBD alleles (.AA, .BB)).toReal = 0 ∧
    (errorFreeIBD alleles (.AB, .BB)).toReal = 2 / 27 ∧
    (errorFreeIBD alleles (.BB, .BB)).toReal = 1 / 27 := by
  norm_num [model.true_AAAA, model.true_AAAB, model.true_ABAB, model.true_AABB,
    model.true_ABBB, model.true_BBBB, allele_frequencies.1, allele_frequencies.2]

private theorem observed_probabilities :
    ibdProbability alleles errors .AA .AA = 58843 / 270000 ∧
    ibdProbability alleles errors .AA .AB = 21907 / 135000 ∧
    ibdProbability alleles errors .AA .BB = 209 / 10000 ∧
    ibdProbability alleles errors .AB .AB = 5081 / 22500 := by
  norm_num [model.observed_AAAA, model.observed_AAAB, model.observed_AABB,
    model.observed_ABAB, patternWeight, allele_frequencies.1, allele_frequencies.2,
    error_frequency]

example : ibdProbability alleles errors .AB .AA = 21907 / 135000 := by
  rw [model.individual_symmetry]
  exact observed_probabilities.2.1

example : ibdProbability (alleles.map Bool.not) errors .BB .AB = 21907 / 135000 := by
  have hs := model.allele_symmetry .AA .AB
  simpa only [exchangeAlleles, observed_probabilities.2.1] using hs

example : (observedGenotype alleles errors .AA).toReal = 361 / 900 ∧
    (observedGenotype alleles errors .AB).toReal = 209 / 450 ∧
    (observedGenotype alleles errors .BB).toReal = 121 / 900 ∧
    nonIBDProbability alleles errors .AA .AB = 75449 / 405000 := by
  norm_num [model.nonIBD_product, model.nonIBD_AA, model.nonIBD_AB, model.nonIBD_BB,
    observed_frequencies.1, observed_frequencies.2]

private theorem null_AAAA :
    nonIBDProbability alleles errors .AA .AA = 130321 / 810000 := by
  norm_num [model.nonIBD_product, model.nonIBD_AA, observed_frequencies.1]

example : lod alleles errors missing aa = 0 ∧ lod alleles errors aa missing = 0 := by
  constructor
  · exact lod_laws.missing _ _ _ _ (Or.inl rfl)
  · exact lod_laws.missing _ _ _ _ (Or.inr rfl)

example : lod alleles errors aa aa = (Real.logb 10 (489 / 361) : WithBot ℝ) := by
  have hl := lod_laws.complete alleles errors aa aa .AA .AA rfl rfl
    (by rw [observed_probabilities.1]; norm_num) (by rw [null_AAAA]; norm_num)
  norm_num [observed_probabilities.1, null_AAAA] at hl ⊢
  exact hl

private theorem zero_pair : ibdProbability alleles noErrors .AA .BB = 0 ∧
    nonIBDProbability alleles noErrors .AA .BB = 4 / 81 := by
  have hm := singleMarkerIBDLod_specification.1 alleles noErrors
  have he : frequency noErrors true = 0 := by simp [frequency, noErrors]
  have hb := hm.frequency_correction
  have hs :=
    (singleMarkerIBDLod_specification.1
      (observedAlleles alleles noErrors) noErrors).frequencies_sum
  rw [he, allele_frequencies.2] at hb
  have hfb : frequency (observedAlleles alleles noErrors) false = 1 / 3 := by linarith
  have hfa : frequency (observedAlleles alleles noErrors) true = 2 / 3 := by linarith
  norm_num [hm.observed_AABB, patternWeight, he, hm.nonIBD_product, hm.nonIBD_AA,
    hm.nonIBD_BB, hfa, hfb]

example : lod alleles noErrors aa bb = ⊥ := by
  exact lod_laws.zero_numerator alleles noErrors aa bb .AA .BB rfl rfl zero_pair.1
    (by rw [zero_pair.2]; norm_num)

private theorem other_pair : ibdProbability otherAlleles noErrors .AB .BB = 4 / 27 ∧
    nonIBDProbability otherAlleles noErrors .AB .BB = 16 / 81 := by
  have hm := singleMarkerIBDLod_specification.1 otherAlleles noErrors
  have hf : frequency otherAlleles true = 1 / 3 ∧ frequency otherAlleles false = 2 / 3 := by
    norm_num [frequency, otherAlleles, PMF.ofFintype_apply]
  have he : frequency noErrors true = 0 := by simp [frequency, noErrors]
  have hb := hm.frequency_correction
  have hs :=
    (singleMarkerIBDLod_specification.1
      (observedAlleles otherAlleles noErrors) noErrors).frequencies_sum
  rw [he, hf.2] at hb
  have hfb : frequency (observedAlleles otherAlleles noErrors) false = 2 / 3 := by linarith
  have hfa : frequency (observedAlleles otherAlleles noErrors) true = 1 / 3 := by linarith
  have hi := hm.allele_symmetry .AB .BB
  have hp : otherAlleles.map Bool.not = alleles := by
    ext b
    cases b <;>
      simp only [PMF.map_apply, tsum_fintype, Fintype.sum_bool, otherAlleles, alleles,
        PMF.ofFintype_apply] <;> norm_num
  have hi' : ibdProbability otherAlleles noErrors .AB .BB = 4 / 27 := by
    rw [exchangeAlleles, exchangeAlleles, hp] at hi
    rw [(singleMarkerIBDLod_specification.1 alleles noErrors).individual_symmetry] at hi
    have haa := (singleMarkerIBDLod_specification.1 alleles noErrors).observed_AAAB
    norm_num [patternWeight, he, allele_frequencies.1, allele_frequencies.2] at haa
    linarith
  constructor
  · exact hi'
  · norm_num [hm.nonIBD_product, hm.nonIBD_AB, hm.nonIBD_BB, hfa, hfb]

example : lod alleles errors aa aa + lod otherAlleles noErrors ab bb +
    lod alleles errors missing aa = logLikelihoodRatio (1467 / 1444) := by
  have hl := lod_laws.sum_eq_log_product 3 ![alleles, otherAlleles, alleles]
    ![errors, noErrors, errors] ![aa, ab, missing] ![aa, bb, aa] (by
      intro i x y hx hy
      fin_cases i
      · simp [calledGenotype, genotype] at hx hy
        subst x; subst y
        change 0 < nonIBDProbability alleles errors .AA .AA
        rw [null_AAAA]
        norm_num
      · simp [calledGenotype, genotype] at hx hy
        subst x; subst y
        change 0 < nonIBDProbability otherAlleles noErrors .AB .BB
        rw [other_pair.2]
        norm_num
      · simp [calledGenotype] at hx)
  norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, likelihoodRatio, calledGenotype,
    genotype, observed_probabilities.1, null_AAAA, other_pair.1, other_pair.2] at hl
  simpa only [add_assoc] using hl

example : lod alleles noErrors aa bb + lod alleles errors aa aa = ⊥ := by
  have hl := lod_laws.sum_eq_log_product 2 ![alleles, alleles]
    ![noErrors, errors] ![aa, aa] ![bb, aa] (by
      intro i x y hx hy
      fin_cases i
      · simp [calledGenotype, genotype] at hx hy
        subst x; subst y
        change 0 < nonIBDProbability alleles noErrors .AA .BB
        rw [zero_pair.2]
        norm_num
      · simp [calledGenotype, genotype] at hx hy
        subst x; subst y
        change 0 < nonIBDProbability alleles errors .AA .AA
        rw [null_AAAA]
        norm_num)
  simpa [Fin.sum_univ_succ, Fin.prod_univ_succ, likelihoodRatio, calledGenotype,
    genotype, zero_pair.1, logLikelihoodRatio] using hl

example : lod alleles errors (none, some false) ab = 0 :=
  lod_laws.missing _ _ _ _ (Or.inl rfl)

end DomainsTest.Biology.SingleMarkerIBDLod
