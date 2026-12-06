/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HigherANumbersPeriodicSumHigherANumberLatticeCountPeriodSmallD
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for periods of higher `a`-numbers for small `d`

Concrete lattice counts exercise `d = 1`, `d = 2`, and complementary fractional parts.
An odd period at `p = 2` excludes smaller eventual periods at arbitrary thresholds.
A terminating expansion tests the delay boundary and its preceding level.

Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
*Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*, INTEGERS 26 (2026), Article A78,
Corollary 6.
-/

namespace MathlibExtTest.NumberTheory.HigherANumbersPeriodicSumHigherANumberLatticeCountPeriodSmallD

open MetaMathlibExt Finset

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private noncomputable def residual (p d r n : ℕ) : ℚ :=
  higherANumberLatticeCount p d r n -
    1 / 2 * ((towerTau p d)⁻¹ - (towerGamma p d r)⁻¹) * (p : ℚ) ^ (2 * n)

private lemma period_eight : basePPeriod 3 (1 / 8) = 2 := by
  unfold basePPeriod
  have hd : primeToPDen 3 (1 / 8) = 8 := by
    have hden : (1 / 8 : ℚ).den = 8 := by
      have h : ((1 / 8 : ℚ).den : ℤ) = 8 :=
        Rat.den_div_eq_of_coprime (by norm_num) (by decide)
      exact_mod_cast h
    have hval : multiplicity 3 8 = 0 := multiplicity_eq_zero_of_not_dvd (by decide)
    norm_num [primeToPDen, Nat.padicValNat_def, hden, hval]
  rw [hd]
  exact orderOf_eq_prime (by decide) (by decide)

private lemma period_four : basePPeriod 3 (1 / 4) = 2 := by
  unfold basePPeriod
  have hd : primeToPDen 3 (1 / 4) = 4 := by
    have hden : (1 / 4 : ℚ).den = 4 := by
      have h : ((1 / 4 : ℚ).den : ℤ) = 4 :=
        Rat.den_div_eq_of_coprime (by norm_num) (by decide)
      exact_mod_cast h
    have hval : multiplicity 3 4 = 0 := multiplicity_eq_zero_of_not_dvd (by decide)
    norm_num [primeToPDen, Nat.padicValNat_def, hden, hval]
  rw [hd]
  exact orderOf_eq_prime (by decide) (by decide)

private lemma period_seven : basePPeriod 2 (1 / 7) = 3 := by
  unfold basePPeriod
  have hd : primeToPDen 2 (1 / 7) = 7 := by
    have hden : (1 / 7 : ℚ).den = 7 := by
      have h : ((1 / 7 : ℚ).den : ℤ) = 7 :=
        Rat.den_div_eq_of_coprime (by norm_num) (by decide)
      exact_mod_cast h
    have hval : multiplicity 2 7 = 0 := multiplicity_eq_zero_of_not_dvd (by decide)
    norm_num [primeToPDen, Nat.padicValNat_def, hden, hval]
  rw [hd]
  exact orderOf_eq_prime (by decide) (by decide)

private lemma delay_eight : basePDelay 3 (1 / 8) = 0 := by
  have hden : (1 / 8 : ℚ).den = 8 := by
    have h : ((1 / 8 : ℚ).den : ℤ) = 8 :=
      Rat.den_div_eq_of_coprime (by norm_num) (by decide)
    exact_mod_cast h
  have hnum : (1 / 8 : ℚ).num = 1 :=
    Rat.num_div_eq_of_coprime (by norm_num) (by decide)
  have hval : multiplicity 3 8 = 0 := multiplicity_eq_zero_of_not_dvd (by decide)
  norm_num [basePDelay, padicValRat_def, padicValInt, Nat.padicValNat_def, hden, hnum, hval]

private lemma delay_four : basePDelay 3 (1 / 4) = 0 := by
  have hden : (1 / 4 : ℚ).den = 4 := by
    have h : ((1 / 4 : ℚ).den : ℤ) = 4 :=
      Rat.den_div_eq_of_coprime (by norm_num) (by decide)
    exact_mod_cast h
  have hnum : (1 / 4 : ℚ).num = 1 :=
    Rat.num_div_eq_of_coprime (by norm_num) (by decide)
  have hval : multiplicity 3 4 = 0 := multiplicity_eq_zero_of_not_dvd (by decide)
  norm_num [basePDelay, padicValRat_def, padicValInt, Nat.padicValNat_def, hden, hnum, hval]

private lemma mu_three_one (i : ℕ) : towerMu 3 1 i = 4 * i := by
  have hmul : towerTau 3 1 * i = ((4 * i : ℕ) : ℚ) := by norm_num [towerTau]
  unfold towerMu
  rw [hmul]
  split_ifs
  · rw [Int.floor_natCast]
    norm_num
  · rw [Int.ceil_natCast]
    norm_num

private lemma mu_three_two (i : ℕ) : towerMu 3 2 i = 2 * i := by
  have hmul : towerTau 3 2 * i = ((2 * i : ℕ) : ℚ) := by norm_num [towerTau]
  unfold towerMu
  rw [hmul]
  split_ifs
  · rw [Int.floor_natCast]
    norm_num
  · rw [Int.ceil_natCast]
    norm_num

private lemma count_three_one_two : higherANumberLatticeCount 3 1 2 2 = 5 := by
  have hcut : ⌊((3 : ℕ) : ℚ) ^ 2 / towerGamma 3 1 2⌋₊ = 1 := by
    norm_num [towerGamma]
    exact (Nat.floor_eq_iff' (by decide)).2 (by norm_num)
  have hpoints : ((Icc 1 (3 ^ 2) ×ˢ Icc 1 (3 ^ 2 - 1)).filter fun ij : ℕ × ℕ =>
      ⌊((3 : ℕ) : ℚ) ^ 2 / towerGamma 3 1 2⌋₊ < ij.1 ∧ towerMu 3 1 ij.1 ≤ ij.2) =
      {(2, 8)} := by
    ext ⟨i, j⟩
    simp only [mem_filter, mem_product, mem_Icc, mem_singleton, Prod.mk.injEq,
      hcut, mu_three_one]
    norm_num only [Nat.reducePow, Nat.reduceSub]
    omega
  rw [higherANumberLatticeCount, hpoints, hcut]
  norm_num

theorem count_three_one_four : higherANumberLatticeCount 3 1 2 4 = 410 := by
  have h := (higherANumberLatticeCount_period_small_d 3 1 (by decide) (Or.inl rfl)
    2 (by decide)).1 2 (by norm_num [towerGamma, delay_eight])
  norm_num [towerGamma, towerTau, period_eight, count_three_one_two] at h
  linarith

theorem complementary_residuals : residual 3 2 2 1 = -1 / 8 ∧ residual 3 2 2 2 = -1 / 8 := by
  have hcut1 : ⌊((3 : ℕ) : ℚ) ^ 1 / towerGamma 3 2 2⌋₊ = 0 := by norm_num [towerGamma]
  have hcut2 : ⌊((3 : ℕ) : ℚ) ^ 2 / towerGamma 3 2 2⌋₊ = 2 := by
    norm_num [towerGamma]
    exact (Nat.floor_eq_iff' (by decide)).2 (by norm_num)
  have hpoints1 : ((Icc 1 (3 ^ 1) ×ˢ Icc 1 (3 ^ 1 - 1)).filter fun ij : ℕ × ℕ =>
      ⌊((3 : ℕ) : ℚ) ^ 1 / towerGamma 3 2 2⌋₊ < ij.1 ∧ towerMu 3 2 ij.1 ≤ ij.2) =
      {(1, 2)} := by
    ext ⟨i, j⟩
    simp only [mem_filter, mem_product, mem_Icc, mem_singleton, Prod.mk.injEq,
      hcut1, mu_three_two]
    norm_num only [pow_one, Nat.reduceSub]
    omega
  have hpoints2 : ((Icc 1 (3 ^ 2) ×ˢ Icc 1 (3 ^ 2 - 1)).filter fun ij : ℕ × ℕ =>
      ⌊((3 : ℕ) : ℚ) ^ 2 / towerGamma 3 2 2⌋₊ < ij.1 ∧ towerMu 3 2 ij.1 ≤ ij.2) =
      {(3, 6), (3, 7), (3, 8), (4, 8)} := by
    ext ⟨i, j⟩
    simp only [mem_filter, mem_product, mem_Icc, mem_insert, mem_singleton, Prod.mk.injEq,
      hcut2, mu_three_two]
    norm_num only [Nat.reducePow, Nat.reduceSub]
    omega
  constructor
  · rw [residual, higherANumberLatticeCount, hpoints1, hcut1]
    norm_num [towerTau, towerGamma]
  · rw [residual, higherANumberLatticeCount, hpoints2, hcut2]
    norm_num [towerTau, towerGamma]

theorem count_three_two_three : higherANumberLatticeCount 3 2 2 3 = 91 := by
  have h := (higherANumberLatticeCount_period_small_d 3 2 (by decide) (Or.inr rfl)
    2 (by decide)).1 1 (by norm_num [towerGamma, delay_four])
  have hbase := complementary_residuals.1
  norm_num [residual, towerGamma, towerTau, period_four] at h hbase
  linarith

theorem no_eventual_period_one_or_two (L N : ℕ) (hL : L = 1 ∨ L = 2) :
    ¬ (∀ n ≥ N, residual 2 1 4 (n + L) = residual 2 1 4 n) := by
  intro h
  have hdiv := (higherANumberLatticeCount_period_small_d 2 1 (by decide) (Or.inl rfl)
    4 (by decide)).2 L N (by omega) h
  norm_num [towerGamma, period_seven] at hdiv
  rcases hL with rfl | rfl <;> norm_num at hdiv

private lemma terminating_parameters : basePDelay 3 (1 / 3) = 1 ∧ basePPeriod 3 (1 / 3) = 1 := by
  have hden : (1 / 3 : ℚ).den = 3 := by
    have h : ((1 / 3 : ℚ).den : ℤ) = 3 :=
      Rat.den_div_eq_of_coprime (by norm_num) (by decide)
    exact_mod_cast h
  have hnum : (1 / 3 : ℚ).num = 1 :=
    Rat.num_div_eq_of_coprime (by norm_num) (by decide)
  have hval : multiplicity 3 3 = 1 :=
    multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  constructor
  · norm_num [basePDelay, padicValRat_def, padicValInt, Nat.padicValNat_def, hden, hnum, hval]
  · have hd : primeToPDen 3 (1 / 3) = 1 := by
      norm_num [primeToPDen, Nat.padicValNat_def, hden, hval]
    rw [basePPeriod, hd]
    exact orderOf_eq_one_iff.mpr (Subsingleton.elim _ _)

private lemma count_terminating_one : higherANumberLatticeCount 3 2 1 1 = 1 := by
  have hcut : ⌊((3 : ℕ) : ℚ) ^ 1 / towerGamma 3 2 1⌋₊ = 1 := by norm_num [towerGamma]
  have hpoints : ((Icc 1 (3 ^ 1) ×ˢ Icc 1 (3 ^ 1 - 1)).filter fun ij : ℕ × ℕ =>
      ⌊((3 : ℕ) : ℚ) ^ 1 / towerGamma 3 2 1⌋₊ < ij.1 ∧ towerMu 3 2 ij.1 ≤ ij.2) = ∅ := by
    ext ⟨i, j⟩
    simp only [mem_filter, mem_product, mem_Icc, Finset.notMem_empty, iff_false,
      hcut, mu_three_two]
    norm_num only [pow_one, Nat.reduceSub]
    omega
  rw [higherANumberLatticeCount, hpoints, hcut]
  norm_num

theorem terminating_delay_boundary :
    higherANumberLatticeCount 3 2 1 2 = 7 ∧ residual 3 2 1 1 ≠ residual 3 2 1 0 := by
  constructor
  · have h := (higherANumberLatticeCount_period_small_d 3 2 (by decide) (Or.inr rfl)
      1 (by decide)).1 1 (by norm_num [towerGamma, terminating_parameters.1])
    norm_num [towerGamma, towerTau, terminating_parameters.2, count_terminating_one] at h
    linarith
  · norm_num [residual, count_terminating_one, higherANumberLatticeCount_three_two_one_zero,
      towerTau, towerGamma]

end MathlibExtTest.NumberTheory.HigherANumbersPeriodicSumHigherANumberLatticeCountPeriodSmallD
