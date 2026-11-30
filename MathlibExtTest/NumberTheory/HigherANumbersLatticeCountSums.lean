/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HigherANumbersLatticeCountSums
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

-- The existing count computation checks the degenerate level independently.
example : higherANumberLatticeCount 3 2 1 0 = 0 :=
  higherANumberLatticeCount_three_two_one_zero

-- A client can obtain the count from both identities without unfolding the lattice model.
example : higherANumberLatticeCount 5 4 2 1 = 5 ∧ higherANumberLatticeCount 5 4 2 1 = 5 := by
  have h := higherANumberLatticeCount_eq_sums 5 4 (by decide) 2 1
  exact ⟨h.1.trans first_rhs, h.2.trans second_rhs⟩

end MathlibExtTest.NumberTheory.HigherANumbersLatticeCountSums
