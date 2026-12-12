/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.HaploidDosageEmission

import Mathlib.Tactic.NormNum

/-!
# Tests for haploid-dosage emission likelihoods

The first instance has allele frequency `1 / 2` and dosages `1 / 4`, `3 / 4`.
Its observation kernel has true mass equal to the product posterior. The asymmetric instance
has frequency `1 / 3`, dosages `((1 / 4, 2 / 5), (3 / 5, 3 / 4))`, and a normalized kernel
with true mass `(1 / 81) * productPosterior / referencePrior`. Its Bayes posterior hypothesis
is proved explicitly.

## Main results

* `DomainsTest.Biology.StatisticalGenetics.HaploidDosageEmission.hp0_strict_test` and
  `DomainsTest.Biology.StatisticalGenetics.HaploidDosageEmission.hp1_strict_test`:
  the allele frequency lies strictly between zero and one.
* `DomainsTest.Biology.StatisticalGenetics.HaploidDosageEmission.test_none`:
  the non-IBD score is one.
* `DomainsTest.Biology.StatisticalGenetics.HaploidDosageEmission.test_true_true` and
  `DomainsTest.Biology.StatisticalGenetics.HaploidDosageEmission.test_false_false`:
  matching haplotypes have score `5 / 4`.
* `DomainsTest.Biology.StatisticalGenetics.HaploidDosageEmission.test_true_false` and
  `DomainsTest.Biology.StatisticalGenetics.HaploidDosageEmission.test_false_true`:
  mixed haplotypes have score `3 / 4`.
* `DomainsTest.Biology.StatisticalGenetics.HaploidDosageEmission.test_asymmetric_scores`:
  all five states have concrete scores, with four distinct IBD scores.
* `DomainsTest.Biology.StatisticalGenetics.HaploidDosageEmission.test_asymmetric_factorization`:
  each likelihood equals `1 / 81` times its concrete score.
* `DomainsTest.Biology.StatisticalGenetics.HaploidDosageEmission.test_asymmetric_ratios`:
  each likelihood ratio equals its concrete score.
* `DomainsTest.Biology.StatisticalGenetics.HaploidDosageEmission.test_asymmetric_likelihood`:
  the likelihood for haplotypes 1A and 2B is `1 / 96`.
-/

namespace DomainsTest.Biology.StatisticalGenetics.HaploidDosageEmission

open WantedExt.Biology.StatisticalGenetics.HaploidDosageEmissionWanted

private noncomputable def x_test : Dosages := ((1 / 4, 3 / 4), (1 / 4, 3 / 4))

private theorem hx1A_test : x_test.1.1 ∈ Set.Icc (0 : ℝ) 1 := by
  norm_num [x_test, Set.mem_Icc]

private theorem hx1B_test : x_test.1.2 ∈ Set.Icc (0 : ℝ) 1 := by
  norm_num [x_test, Set.mem_Icc]

private theorem hx2A_test : x_test.2.1 ∈ Set.Icc (0 : ℝ) 1 := by
  norm_num [x_test, Set.mem_Icc]

private theorem hx2B_test : x_test.2.2 ∈ Set.Icc (0 : ℝ) 1 := by
  norm_num [x_test, Set.mem_Icc]

private theorem pp_nonneg_test (g : Genotype) :
    0 ≤ productPosterior x_test g := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := g
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [productPosterior, dosageFactor, x_test]

private theorem pp_le_one_test (g : Genotype) :
    productPosterior x_test g ≤ 1 := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := g
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [productPosterior, dosageFactor, x_test]

private noncomputable def K_test : Genotype → PMF Bool :=
  fun g => alleleLaw (productPosterior x_test g) (pp_nonneg_test g) (pp_le_one_test g)

public theorem hp0_strict_test : (0 : ℝ) < 1 / 2 := by norm_num

public theorem hp1_strict_test : (1 / 2 : ℝ) < 1 := by norm_num

private theorem prior_half_test (hp0 : (0 : ℝ) ≤ 1 / 2) (hp1 : (1 / 2 : ℝ) ≤ 1)
    (g : Genotype) :
    (referencePrior (1 / 2) hp0 hp1 g).toReal = 1 / 16 := by
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (1 / 2 : ℝ) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := g
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [referencePrior,
      MathlibExt.Biology.PopulationGenetics.HardyWeinberg.iidGenotype_apply,
      MathlibExt.Biology.PopulationGenetics.HardyWeinberg.offspring_apply,
      MathlibExt.Biology.PopulationGenetics.HardyWeinberg.gamete_apply,
      PMF.map_apply, tsum_fintype, Fintype.sum_bool] <;>
    norm_num [alleleLaw, PMF.ofFintype_apply, ← mul_add, hhalf]

private theorem k_test_toReal (g : Genotype) :
    (K_test g true).toReal = productPosterior x_test g := by
  change (ENNReal.ofReal (productPosterior x_test g)).toReal = productPosterior x_test g
  exact ENNReal.toReal_ofReal (pp_nonneg_test g)

private theorem sum_pp_test : ∑ g : Genotype, productPosterior x_test g = 1 := by
  norm_num [productPosterior, dosageFactor, x_test, Fintype.sum_prod_type]

private theorem likelihood_none_test :
    likelihood (1 / 2) hp0_strict_test.le hp1_strict_test.le K_test none = 1 / 16 := by
  simp only [likelihood, k_test_toReal, stateLaw, prior_half_test,
    ← Finset.sum_mul, sum_pp_test, one_mul]

private theorem hD_test :
    0 < likelihood (1 / 2) hp0_strict_test.le hp1_strict_test.le K_test none := by
  rw [likelihood_none_test]
  norm_num

private theorem hposterior_test (g : Genotype) :
    (referencePrior (1 / 2) hp0_strict_test.le hp1_strict_test.le g).toReal *
      (K_test g true).toReal /
      likelihood (1 / 2) hp0_strict_test.le hp1_strict_test.le K_test none =
      productPosterior x_test g := by
  rw [prior_half_test, k_test_toReal, likelihood_none_test]
  exact mul_div_cancel_left₀ _ (by norm_num : (1 / 16 : ℝ) ≠ 0)

public theorem test_none :
    bayesScore (1 / 2) hp0_strict_test.le hp1_strict_test.le
      ((1 / 4, 3 / 4), (1 / 4, 3 / 4)) none = 1 := by
  exact (likelihood_eq_bayesScore (1 / 2) hp0_strict_test hp1_strict_test
    x_test hx1A_test hx1B_test hx2A_test hx2B_test K_test hD_test hposterior_test none).2.1

public theorem test_true_true :
    bayesScore (1 / 2) hp0_strict_test.le hp1_strict_test.le
      ((1 / 4, 3 / 4), (1 / 4, 3 / 4)) (some (true, true)) = 5 / 4 := by
  have h := (likelihood_eq_bayesScore (1 / 2) hp0_strict_test hp1_strict_test
    x_test hx1A_test hx1B_test hx2A_test hx2B_test K_test hD_test hposterior_test
    (some (true, true))).2.1
  norm_num [x_test] at h
  exact h

public theorem test_true_false :
    bayesScore (1 / 2) hp0_strict_test.le hp1_strict_test.le
      ((1 / 4, 3 / 4), (1 / 4, 3 / 4)) (some (true, false)) = 3 / 4 := by
  have h := (likelihood_eq_bayesScore (1 / 2) hp0_strict_test hp1_strict_test
    x_test hx1A_test hx1B_test hx2A_test hx2B_test K_test hD_test hposterior_test
    (some (true, false))).2.1
  norm_num [x_test] at h
  exact h

public theorem test_false_true :
    bayesScore (1 / 2) hp0_strict_test.le hp1_strict_test.le
      ((1 / 4, 3 / 4), (1 / 4, 3 / 4)) (some (false, true)) = 3 / 4 := by
  have h := (likelihood_eq_bayesScore (1 / 2) hp0_strict_test hp1_strict_test
    x_test hx1A_test hx1B_test hx2A_test hx2B_test K_test hD_test hposterior_test
    (some (false, true))).2.1
  norm_num [x_test] at h
  exact h

public theorem test_false_false :
    bayesScore (1 / 2) hp0_strict_test.le hp1_strict_test.le
      ((1 / 4, 3 / 4), (1 / 4, 3 / 4)) (some (false, false)) = 5 / 4 := by
  have h := (likelihood_eq_bayesScore (1 / 2) hp0_strict_test hp1_strict_test
    x_test hx1A_test hx1B_test hx2A_test hx2B_test K_test hD_test hposterior_test
    (some (false, false))).2.1
  norm_num [x_test] at h
  exact h

private theorem hp0_asymmetric : (0 : ℝ) < 1 / 3 := by norm_num

private theorem hp1_asymmetric : (1 / 3 : ℝ) < 1 := by norm_num

private noncomputable def x_asymmetric : Dosages := ((1 / 4, 2 / 5), (3 / 5, 3 / 4))

private theorem hx_asymmetric :
    x_asymmetric.1.1 ∈ Set.Icc (0 : ℝ) 1 ∧ x_asymmetric.1.2 ∈ Set.Icc (0 : ℝ) 1 ∧
      x_asymmetric.2.1 ∈ Set.Icc (0 : ℝ) 1 ∧ x_asymmetric.2.2 ∈ Set.Icc (0 : ℝ) 1 := by
  norm_num [x_asymmetric, Set.mem_Icc]

private theorem prior_third (g : Genotype) :
    (referencePrior (1 / 3) hp0_asymmetric.le hp1_asymmetric.le g).toReal =
      productPosterior ((1 / 3, 1 / 3), (1 / 3, 1 / 3)) g := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := g
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [referencePrior,
      MathlibExt.Biology.PopulationGenetics.HardyWeinberg.iidGenotype_apply,
      MathlibExt.Biology.PopulationGenetics.HardyWeinberg.offspring_apply,
      MathlibExt.Biology.PopulationGenetics.HardyWeinberg.gamete_apply,
      PMF.map_apply, tsum_fintype, Fintype.sum_bool] <;>
    norm_num [alleleLaw, PMF.ofFintype_apply, ← mul_add, ENNReal.toReal_add,
      productPosterior, dosageFactor]

private noncomputable def mass_asymmetric (g : Genotype) : ℝ :=
  (1 / 81) * productPosterior x_asymmetric g /
    (referencePrior (1 / 3) hp0_asymmetric.le hp1_asymmetric.le g).toReal

private theorem mass_asymmetric_bounds (g : Genotype) :
    mass_asymmetric g ∈ Set.Icc (0 : ℝ) 1 := by
  rw [mass_asymmetric, prior_third]
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := g
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [productPosterior, dosageFactor, x_asymmetric, Set.mem_Icc]

private noncomputable def K_asymmetric : Genotype → PMF Bool :=
  fun g => alleleLaw (mass_asymmetric g)
    (mass_asymmetric_bounds g).1 (mass_asymmetric_bounds g).2

private theorem K_asymmetric_normalized (g : Genotype) :
    ∑ b : Bool, K_asymmetric g b = 1 := by
  simpa only [tsum_fintype] using (K_asymmetric g).tsum_coe

private theorem K_asymmetric_toReal (g : Genotype) :
    (K_asymmetric g true).toReal = mass_asymmetric g := by
  change (ENNReal.ofReal (mass_asymmetric g)).toReal = mass_asymmetric g
  exact ENNReal.toReal_ofReal (mass_asymmetric_bounds g).1

private theorem prior_third_pos (g : Genotype) :
    0 < (referencePrior (1 / 3) hp0_asymmetric.le hp1_asymmetric.le g).toReal := by
  rw [prior_third]
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := g
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [productPosterior, dosageFactor]

private theorem sum_pp_asymmetric :
    ∑ g : Genotype, productPosterior x_asymmetric g = 1 := by
  norm_num [productPosterior, dosageFactor, x_asymmetric, Fintype.sum_prod_type]

private theorem likelihood_none_asymmetric :
    likelihood (1 / 3) hp0_asymmetric.le hp1_asymmetric.le K_asymmetric none = 1 / 81 := by
  simp only [likelihood, K_asymmetric_toReal, mass_asymmetric, stateLaw,
    div_mul_cancel₀ _ (prior_third_pos _).ne', ← Finset.mul_sum, sum_pp_asymmetric,
    mul_one]

private theorem hD_asymmetric :
    0 < likelihood (1 / 3) hp0_asymmetric.le hp1_asymmetric.le K_asymmetric none := by
  rw [likelihood_none_asymmetric]
  norm_num

private theorem hposterior_asymmetric (g : Genotype) :
    (referencePrior (1 / 3) hp0_asymmetric.le hp1_asymmetric.le g).toReal *
      (K_asymmetric g true).toReal /
      likelihood (1 / 3) hp0_asymmetric.le hp1_asymmetric.le K_asymmetric none =
      productPosterior x_asymmetric g := by
  rw [K_asymmetric_toReal, mass_asymmetric, likelihood_none_asymmetric,
    mul_div_cancel₀ _ (prior_third_pos g).ne']
  exact mul_div_cancel_left₀ _ (by norm_num : (1 / 81 : ℝ) ≠ 0)

private noncomputable def score_asymmetric : State → ℝ
  | none => 1
  | some (true, true) => 9 / 10
  | some (true, false) => 27 / 32
  | some (false, true) => 27 / 25
  | some (false, false) => 9 / 8

private theorem test_asymmetric_scores (s : State) :
    bayesScore (1 / 3) hp0_asymmetric.le hp1_asymmetric.le
      x_asymmetric s = score_asymmetric s := by
  have h := (likelihood_eq_bayesScore (1 / 3) hp0_asymmetric hp1_asymmetric
    x_asymmetric hx_asymmetric.1 hx_asymmetric.2.1 hx_asymmetric.2.2.1
    hx_asymmetric.2.2.2 K_asymmetric hD_asymmetric hposterior_asymmetric s).2.1
  cases s with
  | none => simpa only [score_asymmetric] using h
  | some ij =>
    obtain ⟨i, j⟩ := ij
    cases i <;> cases j <;> norm_num [x_asymmetric, score_asymmetric] at h ⊢ <;> exact h

private theorem test_asymmetric_factorization (s : State) :
    likelihood (1 / 3) hp0_asymmetric.le hp1_asymmetric.le K_asymmetric s =
      (1 / 81) * score_asymmetric s := by
  have h := (likelihood_eq_bayesScore (1 / 3) hp0_asymmetric hp1_asymmetric
    x_asymmetric hx_asymmetric.1 hx_asymmetric.2.1 hx_asymmetric.2.2.1
    hx_asymmetric.2.2.2 K_asymmetric hD_asymmetric hposterior_asymmetric s).1
  simpa only [likelihood_none_asymmetric, test_asymmetric_scores] using h

private theorem test_asymmetric_ratios (s : State) :
    likelihood (1 / 3) hp0_asymmetric.le hp1_asymmetric.le K_asymmetric s /
      likelihood (1 / 3) hp0_asymmetric.le hp1_asymmetric.le K_asymmetric none =
      score_asymmetric s := by
  have h := (likelihood_eq_bayesScore (1 / 3) hp0_asymmetric hp1_asymmetric
    x_asymmetric hx_asymmetric.1 hx_asymmetric.2.1 hx_asymmetric.2.2.1
    hx_asymmetric.2.2.2 K_asymmetric hD_asymmetric hposterior_asymmetric s).2.2
  cases s with
  | none => simpa only [score_asymmetric] using h
  | some ij =>
    obtain ⟨i, j⟩ := ij
    cases i <;> cases j <;> norm_num [x_asymmetric, score_asymmetric] at h ⊢ <;> exact h

private theorem test_asymmetric_likelihood :
    likelihood (1 / 3) hp0_asymmetric.le hp1_asymmetric.le K_asymmetric
      (some (true, false)) = 1 / 96 := by
  have h := test_asymmetric_factorization (some (true, false))
  norm_num [score_asymmetric] at h
  exact h

end DomainsTest.Biology.StatisticalGenetics.HaploidDosageEmission
