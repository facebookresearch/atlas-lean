/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HigherANumbersLatticeCountSums
import MathlibExt.NumberTheory.HigherANumbersLatticeCountGamma
import Mathlib.Tactic.NormNum

/-! Regression checks for the two lattice-count formulas. -/

open Finset MetaMathlibExt

namespace MathlibExtTest.NumberTheory.HigherANumbersLatticeCountSums

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem gamma_cutoff : ⌊(5 : ℚ) ^ 1 / towerGamma 5 4 2⌋₊ = 1 := by
  rw [towerTau_towerGamma_five_four.2]
  exact (Nat.floor_eq_iff' (by decide)).2 (by norm_num)

private theorem tau_cutoff : ⌊(5 : ℚ) ^ 1 / towerTau 5 4⌋₊ = 3 := by
  rw [towerTau_towerGamma_five_four.1]
  exact (Nat.floor_eq_iff' (by decide)).2 (by norm_num)

private theorem delta_three : higherANumberDelta 5 4 3 = 0 := by
  have hpos : 0 < towerTau 5 4 * (3 : ℕ) := by
    rw [towerTau_towerGamma_five_four.1]
    norm_num
  have h := towerMu_eq_floor_add_delta 5 4 hpos
  rw [towerMu_five_four_three, towerTau_towerGamma_five_four.1] at h
  norm_num at h
  omega

-- The triangular term is 2, and the lattice points are (2,3), (2,4), (3,4).
example : higherANumberLatticeCount 5 4 2 1 = 5 :=
  higherANumberLatticeCount_five_four_two_one

-- Independently evaluate the first right-hand side: 2 + (2 + 1) - 0 = 5.
private theorem first_rhs : (∑ i ∈ Icc 1 ⌊(5 : ℚ) ^ 1 / towerGamma 5 4 2⌋₊,
      (towerGamma 5 4 2 - towerTau 5 4) * i) +
    (∑ i ∈ Ioc ⌊(5 : ℚ) ^ 1 / towerGamma 5 4 2⌋₊ ⌊(5 : ℚ) ^ 1 / towerTau 5 4⌋₊,
      ((5 : ℚ) ^ 1 - ⌊towerTau 5 4 * i⌋)) -
    (∑ i ∈ Ioc ⌊(5 : ℚ) ^ 1 / towerGamma 5 4 2⌋₊ ⌊(5 : ℚ) ^ 1 / towerTau 5 4⌋₊,
      (higherANumberDelta 5 4 i : ℚ)) = 5 := by
  have hprefix : Icc 1 1 = ({1} : Finset ℕ) := by decide
  have htail : Ioc 1 3 = ({2, 3} : Finset ℕ) := by decide
  rw [gamma_cutoff, tau_cutoff, hprefix, htail]
  norm_num [towerTau_towerGamma_five_four.1, towerTau_towerGamma_five_four.2, sum_insert,
    higherANumberDelta_five_four.2, delta_three]

-- The second right-hand side has two distinct floor sums and a cancellation of δ(1).
private theorem second_rhs :
    ((∑ i ∈ Icc 1 ⌊(5 : ℚ) ^ 1 / towerTau 5 4⌋₊, ((5 : ℚ) ^ 1 - ⌊towerTau 5 4 * i⌋)) -
      (∑ i ∈ Icc 1 ⌊(5 : ℚ) ^ 1 / towerGamma 5 4 2⌋₊,
        ((5 : ℚ) ^ 1 - ⌊towerGamma 5 4 2 * i⌋))) -
    ((∑ i ∈ Icc 1 ⌊(5 : ℚ) ^ 1 / towerTau 5 4⌋₊, (higherANumberDelta 5 4 i : ℚ)) -
      (∑ i ∈ Icc 1 ⌊(5 : ℚ) ^ 1 / towerGamma 5 4 2⌋₊, (higherANumberDelta 5 4 i : ℚ))) = 5 := by
  have hshort : Icc 1 1 = ({1} : Finset ℕ) := by decide
  have hlong : Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [gamma_cutoff, tau_cutoff, hshort, hlong]
  norm_num [towerTau_towerGamma_five_four.1, towerTau_towerGamma_five_four.2, sum_insert,
    higherANumberDelta_five_four.1, higherANumberDelta_five_four.2, delta_three]

-- At r = 4 the γ-cutoff is 0, so the active rows include row 1.
private theorem gamma_cutoff_zero : ⌊(5 : ℚ) ^ 1 / towerGamma 5 4 4⌋₊ = 0 := by
  rw [towerGamma_five_four_four]
  exact Nat.floor_eq_zero.mpr (by norm_num)

-- The units digit of τ is 1 and its first fractional digit is 2 in base 5,
-- so row 1 rounds up to start at 2. Rows 2 and 3 start at 3 and 4.
example : ((Icc 1 4).filter fun j : ℕ => towerMu 5 4 1 ≤ (j : ℤ)).card = 3 ∧
    ((Icc 1 4).filter fun j : ℕ => towerMu 5 4 2 ≤ (j : ℤ)).card = 2 ∧
    ((Icc 1 4).filter fun j : ℕ => towerMu 5 4 3 ≤ (j : ℤ)).card = 1 := by
  have hround := towerMu_eq_floor_add_delta 5 4 (i := 1) (by
    rw [towerTau_towerGamma_five_four.1]
    norm_num)
  have hfirst : towerMu 5 4 1 = 2 := by
    rw [hround, towerTau_towerGamma_five_four.1, higherANumberDelta_five_four.1]
    norm_num
  rw [hfirst, towerMu_five_four_two, towerMu_five_four_three]
  decide

-- Separately evaluate the uncorrected floor sum and the net correction.
private theorem active_sums :
    (∑ i ∈ Icc (1 : ℕ) 3, ((5 : ℚ) - ⌊towerTau 5 4 * i⌋)) = 7 ∧
    (∑ i ∈ Icc 1 3, (higherANumberDelta 5 4 i : ℚ)) = 1 := by
  have hrows : Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [hrows]
  norm_num [towerTau_towerGamma_five_four.1, sum_insert, higherANumberDelta_five_four.1,
    higherANumberDelta_five_four.2, delta_three]

-- Both formulas subtract the active correction, giving 6 rather than 7.
example : higherANumberLatticeCount 5 4 4 1 = 6 ∧ higherANumberLatticeCount 5 4 4 1 = 6 := by
  have h := higherANumberLatticeCount_eq_sums 5 4 (by decide) 4 1
  have hprefix : Icc 1 0 = (∅ : Finset ℕ) := by decide
  have hrows : Ioc 0 3 = (Icc 1 3 : Finset ℕ) := by decide
  simp only [Nat.cast_ofNat] at h
  rw [gamma_cutoff_zero, tau_cutoff, hprefix, hrows, pow_one] at h
  simpa only [sum_empty, zero_add, sub_zero, active_sums.1, active_sums.2,
    show (7 : ℚ) - 1 = 6 by norm_num] using h

-- The existing count computation checks the degenerate level independently.
example : higherANumberLatticeCount 3 2 1 0 = 0 :=
  higherANumberLatticeCount_three_two_one_zero

-- A client can obtain the count from both identities without unfolding the lattice model.
example : higherANumberLatticeCount 5 4 2 1 = 5 ∧ higherANumberLatticeCount 5 4 2 1 = 5 := by
  have h := higherANumberLatticeCount_eq_sums 5 4 (by decide) 2 1
  exact ⟨h.1.trans first_rhs, h.2.trans second_rhs⟩

end MathlibExtTest.NumberTheory.HigherANumbersLatticeCountSums
