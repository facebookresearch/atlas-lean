/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.PlasmidHeterozygosity
import Mathlib.Tactic

/-!
# Tests for the copy-number threshold of plasmid heterozygosity

Values of the model's definitions for small copy numbers, checked against Dewan and Uecker
(2025): the division probability, the hypergeometric segregation of regular replication
(`P(1 → (1, 1)) = 4/6` for `n = 2`: two thirds of the daughters of heterozygotes are
heterozygous, as their Discussion says), the Pólya urn of random replication, the replication
law of a new mutant against the closed form of their Eq. (5), the thresholds, the segregation
eigenvalues, and the main theorem at concrete parameters on both sides of the threshold. The
model's parameters are satisfiable (`isBinarySplitting` at `n = 2`).
-/

open MeasureTheory Filter Topology Finset ProbabilityTheory
open MathlibExt.Probability.MultitypeGaltonWatson

namespace DomainsTest.Biology.PopulationGenetics.PlasmidHeterozygosity

open Domains.Biology.PopulationGenetics.PlasmidHeterozygosity

/-! ### Rates and fitness -/

/-- A cell with division rate `2` (`s = 1`) divides before dying with probability `2/3`. -/
example : divisionProb 1 = 2 / 3 := by norm_num [divisionProb]

/-- The competing-clock reading of `divisionProb`. -/
example : ((expMeasure (1 + 1)).prod (expMeasure 1)).real {p : ℝ × ℝ | p.1 < p.2} = 2 / 3 := by
  rw [prod_expMeasure_real_lt_eq_divisionProb (by norm_num)]; norm_num [divisionProb]

/-- The dominant fitness function for `n = 4`: homozygotes `s_min`, heterozygotes `s_max`. -/
example : dominantFitness 4 (-1 / 10) 1 0 = -1 / 10 ∧ dominantFitness 4 (-1 / 10) 1 4 = -1 / 10 ∧
    dominantFitness 4 (-1 / 10) 1 2 = 1 := by
  norm_num [dominantFitness]

/-! ### Segregation for `n = 2` -/

/-- Regular replication: a heterozygote gives each daughter one mutant copy with probability
`C(2,1) C(2,1) / C(4,2) = 4/6`, and the daughters `0` and `2` copies with probability `1/6`. -/
example : pairLaw 2 .regular 1 1 1 = 2 / 3 := by
  norm_num [pairLaw, segregationPair, replicationLaw, hypergeometricReal, Nat.choose]

example : pairLaw 2 .regular 1 0 2 = 1 / 6 := by
  norm_num [pairLaw, segregationPair, replicationLaw, hypergeometricReal, Nat.choose]

/-- Random replication: from one mutant copy among two, the urn reaches `1`, `2` or `3` mutant
copies among four with probability `1/3` each. -/
example : replicationLaw 2 .random 1 2 = 1 / 3 := by
  norm_num [replicationLaw, polyaUrnReal]

/-- Random replication: both daughters heterozygous with probability `1/3 · 4/6 = 2/9`. -/
example : pairLaw 2 .random 1 1 1 = 2 / 9 := by
  norm_num [pairLaw, segregationPair, replicationLaw, polyaUrnReal, hypergeometricReal,
    Nat.choose]

/-- The mean heterozygosity of a daughter is `χ i (n - i)` (`n = 2`, `i = 1`). -/
example : ∑ j, ∑ k, pairLaw 2 .regular 1 j k * ((j : ℝ) * (((2 : ℕ) : ℝ) - j)) = 2 / 3 := by
  rw [sum_pairLaw_mul_fst (by norm_num)]; norm_num [segregationEigenvalue]

example : ∑ j, ∑ k, pairLaw 2 .random 1 j k * ((j : ℝ) * (((2 : ℕ) : ℝ) - j)) = 5 / 9 := by
  rw [sum_pairLaw_mul_fst (by norm_num)]; norm_num [segregationEigenvalue]

/-- Non-vacuity: the plasmid model at `n = 2` with `s_min = -1/10`, `s_max = 1` is a binary
splitting. -/
example (r : Replication) : IsBinarySplitting (splitProb 2 (-1 / 10) 1) (pairLaw 2 r) :=
  isBinarySplitting (by norm_num) (by norm_num) (by norm_num) r

/-! ### The new mutant under random replication -/

/-- For `n = 2` the mutant cell ends with `1` or `2` mutant copies with probabilities `5/6` and
`1/6`, the closed form `(2n + (n - 1) m) / (n m (m + 1)) · C(n, m) / C(2n - 1, m)` of Dewan and
Uecker's Eq. (5) at `m = 1, 2`. -/
example : mutantReplication 2 1 = 5 / 6 := by
  norm_num [mutantReplication, polyaUrnReal, Finset.sum_range_succ]

example : mutantReplication 2 2 = 1 / 6 := by
  norm_num [mutantReplication, polyaUrnReal, Finset.sum_range_succ]

example : ((2 * 2 + (2 - 1) * 1 : ℝ) / (2 * 1 * (1 + 1))) * ((Nat.choose 2 1 : ℝ) /
    Nat.choose 3 1) = 5 / 6 := by norm_num [Nat.choose]

example : ((2 * 2 + (2 - 1) * 2 : ℝ) / (2 * 2 * (2 + 1))) * ((Nat.choose 2 2 : ℝ) /
    Nat.choose 3 2) = 1 / 6 := by norm_num [Nat.choose]

/-- For `n = 3`: `P(m = 1) = (3/5 + 4/5 + 1) / 3 = 4/5`, the closed form
`(2 · 3 + 2 · 1) / (3 · 1 · 2) · C(3, 1) / C(5, 1) = 4/5`. -/
example : mutantReplication 3 1 = 4 / 5 := by
  norm_num [mutantReplication, polyaUrnReal, Finset.sum_range_succ]

/-- The closed form of Eq. (5) in general (`mutantReplication_eq`), at `n = 3`, `m = 2`:
`(6 + 2 · 2) / (3 · 2 · 3) · C(3, 2) / C(5, 2) = 1/6`, as the urn gives directly. -/
example : mutantReplication 3 2 = 1 / 6 := by
  rw [mutantReplication_eq (by norm_num) (by norm_num)]
  norm_num [Nat.choose]

example : mutantReplication 3 2 = 1 / 6 := by
  norm_num [mutantReplication, polyaUrnReal, Finset.sum_range_succ]

/-! ### Thresholds -/

example : threshold 2 .regular = 2 := threshold_two_regular

example : threshold 2 .random = 8 := threshold_two_random

example : threshold 3 .regular = 2 / 3 := by norm_num [threshold]

example : threshold 3 .random = 3 / 2 := by norm_num [threshold]

example : segregationEigenvalue 2 .regular = 2 / 3 := by norm_num [segregationEigenvalue]

example : segregationEigenvalue 2 .random = 5 / 9 := by norm_num [segregationEigenvalue]

/-! ### The main theorem at concrete parameters -/

/-- Regular replication with `n = 3` copies and `s_max = 1 > 2/3`: establishment is possible. -/
example : 0 < establishmentProb 3 .regular (-1 / 10) 1 :=
  ((copyNumberThreshold_rescue (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    .regular).2.1).2 ⟨by norm_num, by norm_num [threshold]⟩

/-- Regular replication with `n = 2` copies and `s_max = 1 < 2`: establishment is impossible. -/
example : establishmentProb 2 .regular (-1 / 10) 1 = 0 := by
  have h := (copyNumberThreshold_rescue (n := 2) (by norm_num) (smin := -1 / 10) (smax := 1)
    (by norm_num) (by norm_num) (by norm_num) .regular).2.1
  have hnot : ¬ 0 < establishmentProb 2 .regular (-1 / 10) 1 := fun hpos => by
    have := (h.1 hpos).2
    norm_num [threshold] at this
  have hle : establishmentProb 2 .regular (-1 / 10) 1 ≤ 0 := not_lt.1 hnot
  have hQ : extinctionProbability 2 .regular (-1 / 10) 1 1 ≤ 1 := by
    have : ∀ j, IsProbabilityMeasure (offspring 2 .regular (-1 / 10) 1 j) :=
      (isBinarySplitting (by norm_num) (by norm_num) (by norm_num) .regular).isProbabilityMeasure
    exact (extinctionProb_mem_Icc (offspring 2 .regular (-1 / 10) 1)).2 1
  simp only [establishmentProb] at hle ⊢
  linarith

/-- Random replication with `n = 3` copies and `s_max = 2 > 3/2`: establishment is possible,
and so is rescue. -/
example : 0 < rescueProb (1 / 100) 3 1000 (-1 / 10) (establishmentProb 3 .random (-1 / 10) 2) :=
  (((copyNumberThreshold_rescue (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    .random).2.2.1 (by norm_num) (by norm_num)).2).2 ⟨by norm_num, by norm_num [threshold]⟩

/-- The rescue probability of Eq. (6) in closed form. -/
example (P : ℝ) : rescueProb (1 / 100) 3 1000 (-1 / 10) P = 1 - Real.exp (-(270 * P)) := by
  rw [rescueProb_eq (by norm_num)]
  norm_num [abs_of_neg]

end DomainsTest.Biology.PopulationGenetics.PlasmidHeterozygosity
