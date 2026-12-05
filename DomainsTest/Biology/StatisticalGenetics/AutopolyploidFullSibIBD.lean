/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.AutopolyploidFullSibIBD
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.NormNum

/-! # Genotype classes and IBD relationship matrix of an autopolyploid full-sib family: tests -/

open Finset MeasureTheory ProbabilityTheory
open Domains.Biology.StatisticalGenetics.AutopolyploidFullSibIBD
open scoped ENNReal

namespace AutopolyploidFullSibIBDTest

/-! ### Tetraploids: copies `a, b, c, d` of the first parent and `g, h, i, j` of the second -/

-- The genotype classes `abgh`, `abgi` and `cdij`.
def abgh : genotypeClasses 4 :=
  ⟨({0, 1} : Finset (Fin 4)).disjSum {0, 1}, disjSum_mem_genotypeClasses (by decide) (by decide)⟩

def abgi : genotypeClasses 4 :=
  ⟨({0, 1} : Finset (Fin 4)).disjSum {0, 2}, disjSum_mem_genotypeClasses (by decide) (by decide)⟩

def cdij : genotypeClasses 4 :=
  ⟨({2, 3} : Finset (Fin 4)).disjSum {2, 3}, disjSum_mem_genotypeClasses (by decide) (by decide)⟩

-- The tetraploid case of the theorem: its hypotheses hold, there are `p = 36` genotype classes,
-- and `abgh` and `abgi` share three of their four copies.
example : (genotypeClasses 4).card = 36 ∧ sharedCopyMatrix 4 abgh abgi = 3 / 4 ∧
    sharedCopyMatrix 4 abgh abgh = 1 := by
  have h := genotypeClasses_and_ibdRelationshipMatrix.{0, 0} (m := 4) (by decide) (by norm_num)
  refine ⟨h.1.2.2.2.2.2.1, ?_, h.2.1.1 abgh⟩
  rw [sharedCopyMatrix_apply, show (abgh.1 ∩ abgi.1).card = 3 by decide]
  norm_num

-- Classes with no copy in common.
example : sharedCopyMatrix 4 abgh cdij = 0 := by
  rw [sharedCopyMatrix_apply, show (abgh.1 ∩ cdij.1).card = 0 by decide]
  norm_num

-- Each of the six gametes of a tetraploid parent has probability `1 / 6`; a set of one copy is
-- no gamete.
example : (genotypeLaw 4).map Finset.toLeft {0, 1} = 6⁻¹ ∧
    (genotypeLaw 4).map Finset.toRight {1, 3} = 6⁻¹ ∧
    (genotypeLaw 4).map Finset.toLeft {0} = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [genotypeLaw_map_toLeft, genotypeLaw_map_toRight, Nat.choose]

-- Each genotype class has probability `1 / 36`, and the empty set of copies probability `0`.
example : genotypeLaw 4 abgh.1 = 36⁻¹ ∧ genotypeLaw 4 ∅ = 0 := by
  refine ⟨?_, ?_⟩
  · rw [genotypeLaw_apply, ite_eq_left abgh.2]
    norm_num [Nat.choose]
  · rw [genotypeLaw_apply,
      ite_eq_right fun h ↦ by simpa using card_of_mem_genotypeClasses (by decide) h]

/-! ### Hexaploids: the examples of da Silva Pereira et al. (2020) -/

-- The genotype classes `abcghi`, `abcghj` and `defjkl`.
def abcghi : genotypeClasses 6 :=
  ⟨({0, 1, 2} : Finset (Fin 6)).disjSum {0, 1, 2},
    disjSum_mem_genotypeClasses (by decide) (by decide)⟩

def abcghj : genotypeClasses 6 :=
  ⟨({0, 1, 2} : Finset (Fin 6)).disjSum {0, 1, 3},
    disjSum_mem_genotypeClasses (by decide) (by decide)⟩

def defjkl : genotypeClasses 6 :=
  ⟨({3, 4, 5} : Finset (Fin 6)).disjSum {3, 4, 5},
    disjSum_mem_genotypeClasses (by decide) (by decide)⟩

theorem abcghi_ne_abcghj : abcghi ≠ abcghj := by decide

-- `abcghi` and `abcghj` share five of six copies, `abcghi` and `defjkl` none.
theorem sharedCopyMatrix_abcghi_abcghj : sharedCopyMatrix 6 abcghi abcghj = 5 / 6 := by
  rw [sharedCopyMatrix_apply, show (abcghi.1 ∩ abcghj.1).card = 5 by decide]
  norm_num

example : sharedCopyMatrix 6 abcghi defjkl = 0 := by
  rw [sharedCopyMatrix_apply, show (abcghi.1 ∩ defjkl.1).card = 0 by decide]
  norm_num

theorem sharedCopyMatrix_six_self (j : genotypeClasses 6) : sharedCopyMatrix 6 j j = 1 :=
  sharedCopyMatrix_self (by decide) (by norm_num) j

-- Individual `0` has genotype `abcghi` or `abcghj` with probability `1 / 2` each, and
-- individual `1` has genotype `abcghj`.
noncomputable def Z : Matrix (Fin 2) (genotypeClasses 6) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = abcghi then 1 / 2 else if j = abcghj then 1 / 2 else 0)
    else if j = abcghj then 1 else 0

theorem Z_zero_abcghi : Z 0 abcghi = 1 / 2 := by simp [Z]

theorem Z_zero_abcghj : Z 0 abcghj = 1 / 2 := by simp [Z, abcghi_ne_abcghj.symm]

theorem Z_zero_of_ne {j : genotypeClasses 6} (h₀ : j ≠ abcghi) (h₁ : j ≠ abcghj) : Z 0 j = 0 := by
  simp [Z, h₀, h₁]

theorem Z_one_abcghj : Z 1 abcghj = 1 := by simp [Z]

theorem Z_one_of_ne {j : genotypeClasses 6} (h : j ≠ abcghj) : Z 1 j = 0 := by simp [Z, h]

theorem sharedCopyMatrix_abcghj_abcghi : sharedCopyMatrix 6 abcghj abcghi = 5 / 6 := by
  rw [sharedCopyMatrix_apply, show (abcghj.1 ∩ abcghi.1).card = 5 by decide]
  norm_num

-- A sum over the genotype classes of a function that vanishes off `abcghi` and `abcghj`.
theorem sum_eq_add_of_Z_zero (f : genotypeClasses 6 → ℝ) :
    ∑ j, Z 0 j * f j = 1 / 2 * f abcghi + 1 / 2 * f abcghj := by
  rw [Fintype.sum_eq_add abcghi abcghj abcghi_ne_abcghj fun j hj ↦ by
    rw [Z_zero_of_ne hj.1 hj.2, zero_mul], Z_zero_abcghi, Z_zero_abcghj]

-- `G 0 1 = 1 / 2 * 5 / 6 + 1 / 2 * 1 = 5.5 / 6`, as in the source.
theorem ibdRelationshipMatrix_Z_zero_one : ibdRelationshipMatrix Z 0 1 = 11 / 12 := by
  rw [ibdRelationshipMatrix_apply]
  have hinner (j : genotypeClasses 6) :
      ∑ j', Z 0 j * Z 1 j' * sharedCopyMatrix 6 j j' = Z 0 j * sharedCopyMatrix 6 j abcghj := by
    rw [Fintype.sum_eq_single abcghj fun j' hj' ↦ by rw [Z_one_of_ne hj', mul_zero, zero_mul],
      Z_one_abcghj, mul_one]
  simp_rw [hinner]
  rw [sum_eq_add_of_Z_zero fun j ↦ sharedCopyMatrix 6 j abcghj, sharedCopyMatrix_abcghi_abcghj,
    sharedCopyMatrix_six_self]
  norm_num

-- The diagonal entry of an individual whose genotype is uncertain is below `1`: it averages over
-- two independent draws of its genotype.
theorem ibdRelationshipMatrix_Z_zero_zero : ibdRelationshipMatrix Z 0 0 = 11 / 12 := by
  rw [ibdRelationshipMatrix_apply]
  have hinner (j : genotypeClasses 6) :
      ∑ j', Z 0 j * Z 0 j' * sharedCopyMatrix 6 j j' =
        Z 0 j * (1 / 2 * sharedCopyMatrix 6 j abcghi + 1 / 2 * sharedCopyMatrix 6 j abcghj) := by
    simp_rw [mul_assoc, ← mul_sum]
    rw [sum_eq_add_of_Z_zero fun j' ↦ sharedCopyMatrix 6 j j']
  simp_rw [hinner]
  rw [sum_eq_add_of_Z_zero, sharedCopyMatrix_abcghi_abcghj, sharedCopyMatrix_abcghj_abcghi,
    sharedCopyMatrix_six_self, sharedCopyMatrix_six_self]
  norm_num

-- The diagonal entry of an individual whose genotype is known is `1`.
example : ibdRelationshipMatrix Z 1 1 = 1 := by
  have hsum : ∑ j, Z 1 j = 1 := by
    rw [Fintype.sum_eq_single abcghj fun j hj ↦ Z_one_of_ne hj, Z_one_abcghj]
  refine (ibdRelationshipMatrix_self_eq_one_iff (by decide) (by norm_num) (fun j ↦ ?_) hsum).2
    ⟨abcghj, Z_one_abcghj⟩
  by_cases hj : j = abcghj
  · rw [hj, Z_one_abcghj]
    norm_num
  · rw [Z_one_of_ne hj]

/-! ### The expected fraction of shared copies -/

-- A fair coin decides the genotype of individual `0`; individual `1` has genotype `abcghj`.
noncomputable abbrev coin : Measure Bool := (PMF.uniformFintype Bool).toMeasure

def J (b : Bool) : genotypeClasses 6 := if b then abcghi else abcghj

theorem coin_real_singleton (b : Bool) : coin.real {b} = 1 / 2 := by
  rw [measureReal_def, coin, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
    PMF.uniformFintype_apply, Fintype.card_bool]
  norm_num

theorem coin_real_preimage_J (j : genotypeClasses 6) : coin.real (J ⁻¹' {j}) = Z 0 j := by
  by_cases h₀ : j = abcghi
  · subst h₀
    have : J ⁻¹' {abcghi} = {true} := by
      ext b; cases b <;> simp [J, abcghi_ne_abcghj.symm]
    rw [this, coin_real_singleton, Z_zero_abcghi]
  by_cases h₁ : j = abcghj
  · subst h₁
    have : J ⁻¹' {abcghj} = {false} := by
      ext b; cases b <;> simp [J, abcghi_ne_abcghj]
    rw [this, coin_real_singleton, Z_zero_abcghj]
  have : J ⁻¹' {j} = ∅ := by
    ext b; cases b <;> simp [J, Ne.symm h₀, Ne.symm h₁]
  rw [this, Z_zero_of_ne h₀ h₁, measureReal_empty]

theorem coin_real_preimage_const (j : genotypeClasses 6) :
    coin.real ((fun _ : Bool ↦ abcghj) ⁻¹' {j}) = Z 1 j := by
  by_cases h : j = abcghj
  · subst h
    rw [Set.preimage_const_of_mem rfl, Z_one_abcghj, probReal_univ]
  · rw [Set.preimage_const_of_notMem (Ne.symm h), Z_one_of_ne h, measureReal_empty]

-- The last clause of the theorem on this coin: the expected fraction of the copies of `0` shared
-- with `1` is `G 0 1 = 11 / 12`.
example : ∫ b, (((J b : Finset (Fin 6 ⊕ Fin 6)) ∩ abcghj.1).card : ℝ) / 6 ∂coin = 11 / 12 := by
  have h := ((genotypeClasses_and_ibdRelationshipMatrix (m := 6) (by decide)
    (by norm_num)).2.2 Z).2.2.2 coin 0 1 J (fun _ ↦ abcghj) (measurable_of_countable _)
    measurable_const (indepFun_const_right _ _) coin_real_preimage_J coin_real_preimage_const
  rw [ibdRelationshipMatrix_Z_zero_one] at h
  simpa using h

end AutopolyploidFullSibIBDTest
