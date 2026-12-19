/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeAssemblyConvolutionalCoverage
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for optimal coverage of haplotype assembly via convolutional codes

Concrete values of the generators, the noiseless information factor and the width of a law
with a trailing zero weight, and instances of the main theorem: the uniform laws on `1, 2`
and on `1, 2, 3`, a law concentrated on separation `1` (the adjacent-SNP case) and a law on
separations `1` and `3` with expected separation `2`.
-/

@[expose] public section

open Polynomial

namespace DomainsTest.Biology.ComputationalBiology.HaplotypeAssemblyConvolutionalCoverage

open WantedExt.Biology.HaplotypeAssemblyConvolutionalCoverageWanted
open Domains.Biology.ComputationalBiology.HaplotypeAssemblyCoverage

/-! ### Generators and laws -/

private theorem insertGenerator_three :
    insertGenerator 3 = (1 + X + X ^ 2 : Polynomial (ZMod 2)) := by
  simp [insertGenerator, Finset.sum_range_succ]

private theorem informationFactor_zero : informationFactor 0 = 1 := by
  simp [informationFactor, theta]

private theorem informationFactor_one : informationFactor 1 = 1 := by
  simp [informationFactor, theta]

/-- A law concentrated on separation `1`, with a trailing zero weight. -/
private noncomputable def adjacentLaw : Fin 2 → ℝ := ![1, 0]

private theorem isInsertDistribution_adjacentLaw : IsInsertDistribution adjacentLaw := by
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j <;> simp [adjacentLaw]
  · simp [adjacentLaw, Fin.sum_univ_two]

private theorem nonCatastrophic_adjacentLaw : NonCatastrophic adjacentLaw := by
  unfold NonCatastrophic
  rw [Ideal.eq_top_iff_one]
  exact Ideal.subset_span ⟨0, by simp [adjacentLaw], by simp [insertGenerator]⟩

/-- The trailing zero weight does not count towards the width. -/
private theorem insertWidth_adjacentLaw : insertWidth adjacentLaw = 1 := by
  classical
  have : (Finset.univ.filter fun j : Fin 2 => 0 < adjacentLaw j) = {0} := by
    ext j
    fin_cases j
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      norm_num [adjacentLaw]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      norm_num [adjacentLaw]
  unfold insertWidth
  convert Finset.sup_singleton (f := fun j : Fin 2 => j.val + 1) (b := 0)
  rfl

private theorem expectedInsert_adjacentLaw : expectedInsert adjacentLaw = 1 := by
  simp [expectedInsert, adjacentLaw, Fin.sum_univ_two]

/-- Separations `1` and `3`, each with probability `1/2`. -/
private noncomputable def oneThreeLaw : Fin 3 → ℝ := ![1 / 2, 0, 1 / 2]

private theorem isInsertDistribution_oneThreeLaw : IsInsertDistribution oneThreeLaw := by
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j <;> simp [oneThreeLaw]
  · simp [oneThreeLaw, Fin.sum_univ_three]
    norm_num

private theorem nonCatastrophic_oneThreeLaw : NonCatastrophic oneThreeLaw := by
  unfold NonCatastrophic
  rw [Ideal.eq_top_iff_one]
  exact Ideal.subset_span ⟨0, by simp [oneThreeLaw], by simp [insertGenerator]⟩

private theorem expectedInsert_oneThreeLaw : expectedInsert oneThreeLaw = 2 := by
  simp [expectedInsert, oneThreeLaw, Fin.sum_univ_three]
  norm_num

/-! ### Instances of the main theorem -/

/-- The uniform law on separations `1, 2` without allele errors has optimal coverage `2/3`. -/
example : IsOptimalInsertCoverage (uniformWeights 2) 0 (2 / 3) := by
  have h := (optimal_coverage_convolutional_code 0 le_rfl zero_le_one (by norm_num)).1
  rwa [informationFactor_zero, div_one] at h

/-- The encoder with three streams has free distance `6`. -/
example : freeDistance 3 = 6 :=
  ((optimal_coverage_convolutional_code 0 le_rfl zero_le_one (by norm_num)).2.1 3 le_rfl).1

/-- The uniform law on separations `1, 2, 3` with allele-error probability `1/10` has optimal
coverage `(1/2) / informationFactor (1/10)`. -/
example : IsOptimalInsertCoverage (uniformWeights 3) (1 / 10)
    ((1 / 2) / informationFactor (1 / 10)) := by
  obtain ⟨-, h, he⟩ :=
    (optimal_coverage_convolutional_code (1 / 10) (by norm_num) (by norm_num) (by norm_num)).2.1
      3 le_rfl
  rwa [he] at h

/-- Separation `1` alone recovers the adjacent-SNP threshold `1 / informationFactor p`, the
upper end of the range. -/
example (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : p ≠ 1 / 2) :
    averagedFreeDistance adjacentLaw = 1 ∧
      IsOptimalInsertCoverage adjacentLaw p (1 / informationFactor p) := by
  obtain ⟨-, hd, h, -⟩ := (optimal_coverage_convolutional_code p hp0 hp1 hp).2.2 2 adjacentLaw
    (by norm_num) isInsertDistribution_adjacentLaw nonCatastrophic_adjacentLaw
  rw [hd, expectedInsert_adjacentLaw, min_eq_left (by norm_num)] at h ⊢
  rw [one_mul] at h
  exact ⟨rfl, h⟩

/-- Separations `1` and `3` with expected separation `2` reach the lower end of the range:
the averaged free distance is `2`. -/
example (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : p ≠ 1 / 2) :
    averagedFreeDistance oneThreeLaw = 2 ∧
      IsOptimalInsertCoverage oneThreeLaw p ((1 / informationFactor p) / 2) := by
  obtain ⟨-, hd, h, -⟩ := (optimal_coverage_convolutional_code p hp0 hp1 hp).2.2 3 oneThreeLaw
    (by norm_num) isInsertDistribution_oneThreeLaw nonCatastrophic_oneThreeLaw
  rw [hd, expectedInsert_oneThreeLaw, min_self] at h ⊢
  refine ⟨rfl, ?_⟩
  convert h using 1
  ring

end DomainsTest.Biology.ComputationalBiology.HaplotypeAssemblyConvolutionalCoverage
