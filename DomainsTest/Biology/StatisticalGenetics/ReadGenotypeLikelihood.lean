/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.ReadGenotypeLikelihood
import Mathlib.Tactic.NormNum

/-! # Tests for the joint hard-call and read-count likelihood -/

noncomputable section

open MeasureTheory ProbabilityTheory Domains.Biology.StatisticalGenetics.ReadGenotypeLikelihood
open scoped unitInterval

namespace DomainsTest.Biology.StatisticalGenetics.ReadGenotypeLikelihood

private def studyError : I := ⟨1 / 1000, by constructor <;> norm_num⟩

-- One genotype, not one genotype per read. Redrawing an allele pair independently for
-- each read would give a binomial mass of 1/2 here, not the paper's mixture.
example : (readCountLaw half studyError 2 1).toReal = 250999 / 1000000 ∧
    (readCountLaw half studyError 2 1).toReal ≠ (binomial 2 half).real {1} := by
  norm_num [readCountLaw_apply, half, studyError, binomial_real_singleton, unitInterval.coe_symm_eq]

-- Zero error still leaves heterozygote sampling uncertainty. At the frequency endpoints
-- a single read can only match its homozygous genotype (or be an error).
example : (readCountLaw 0 studyError 1 1).toReal = 1 / 1000 ∧
    (readCountLaw 1 studyError 1 1).toReal = 999 / 1000 ∧
    (readCountLaw half 0 2 2).toReal = 3 / 8 := by
  norm_num [readCountLaw_apply, half, studyError, binomial_real_singleton, unitInterval.coe_symm_eq]

-- At fair-coin error, read counts contain no information about the allele frequency.
example (p : I) (t r : ℕ) : (readCountLaw p half t r).toReal = (binomial t half).real {r} := by
  have hs : unitInterval.symm half = half := Subtype.ext (by norm_num [half, unitInterval.coe_symm_eq])
  rw [readCountLaw_apply, hs]
  ring

-- Counts outside depth have zero probability; at zero coverage the unique feasible count
-- is certain, including at the endpoints. With no hard calls this is a flat likelihood.
example (p ε : I) (t : ℕ) : readCountLaw p ε t (t + 1) = 0 :=
  readCountLaw_zero_of_lt p ε (Nat.lt_succ_self _)

example (p ε : I) : (observedLaw p ε 0 (fun _ : Fin 3 => 0)).real
    {(0, fun _ => 0)} = 1 := by
  simp only [observedLaw_likelihood, binomial_real_zero, pow_zero, mul_one]
  ring_nf
  simp

-- At p=0 the hard call can force zero likelihood regardless of the read error.
example (ε : I) : (observedLaw 0 ε 1 (fun _ : Fin 0 => 0)).real
    {(1, fun _ => 0)} = 0 := by norm_num [observedLaw_likelihood, binomial_real_singleton]

-- Two labeled heterozygotes versus observing only two reference copies in four chromosomes.
-- The two labeled heterozygotes have mass 1/4; the aggregate also includes both orders of
-- opposing homozygotes and has mass 3/8.
example : (∏ _i : Fin 2, (binomial 2 half).real {1}) = 1 / 4 ∧
    (observedLaw half studyError 2 (fun _ : Fin 0 => 0)).real {(2, fun _ => 0)} = 3 / 8 := by
  norm_num [observedLaw_likelihood, binomial_real_singleton, half, Nat.choose]

-- A nonempty joint outcome: one called diploid (one reference copy) and one read-only
-- diploid with two reads split equally between the two alleles.
example : (observedLaw half studyError 1 (fun _ : Fin 1 => 2)).real {(1, fun _ => 1)} =
    250999 / 2000000 := by
  norm_num [observedLaw_likelihood, binomial_real_singleton, half, studyError,
    unitInterval.coe_symm_eq]

-- Normalization is over the data, with no need to condition the data measure again.
example (p ε : I) (n : ℕ) (t : Fin 2 → ℕ) : observedLaw p ε n t Set.univ = 1 := measure_univ

example {m : ℕ} (p ε : I) (n x : ℕ) (t r : Fin m → ℕ) :
    (observedLaw p ε n t).real {(x, r)} ∈ Set.Icc 0 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

end DomainsTest.Biology.StatisticalGenetics.ReadGenotypeLikelihood
