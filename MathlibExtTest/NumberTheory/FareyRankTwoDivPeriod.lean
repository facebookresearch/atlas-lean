/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.FareyRankTwoDivPeriod

open Finset MathlibExt.NumberTheory.FareyNumeratorWanted

-- The actual rank includes the three reduced fractions with numerator 1 below 1/2 at order 5.
example : 3 ≤ fareyRank 5 (1 / 2) := by
  rw [fareyRank_eq_sum_fareyNumeratorCountBelow, ← fareyNumeratorCountBelow_five_one_half]
  exact single_le_sum (fun j _ => Nat.zero_le (fareyNumeratorCountBelow 5 j (1 / 2)))
    (by decide : 1 ∈ Icc 1 5)

-- At order zero there are no positive numerators, even for a cutoff above one.
example : fareyRank 0 2 = 0 := by
  rw [fareyRank_eq_sum_fareyNumeratorCountBelow]
  decide

-- Independent small-denominator count: enumerate reduced positive fractions with integer
-- cross multiplication. Here `a * k < 2 * b` excludes the cutoff itself.
private def concreteRank (n k : ℕ) : ℕ :=
  (((Icc 1 n) ×ˢ (Icc 1 n)).filter
    (fun p => p.1 ≤ p.2 ∧ p.1.Coprime p.2 ∧ p.1 * k < 2 * p.2)).card

example : concreteRank 3 3 = 2 ∧ concreteRank 5 5 = 3 := by decide

-- The independently counted ranks and the totient increment both differ by 28.
example : concreteRank 30 15 = concreteRank 6 3 + 28 ∧
    (12 : ℚ) / 2 * ((4 : ℚ) * (∑ j ∈ Icc 1 4, (Nat.totient j : ℚ) / j) -
      (∑ j ∈ Icc 1 4, (Nat.totient j : ℚ))) = 28 := by
  decide +kernel

-- Client of the period theorem: lcm(1, 2) = 2 and both totients are 1.
example : (fareyRank 5 (2 / 5) : ℚ) = fareyRank 3 (2 / 3) + 1 := by
  have h := fareyRank_two_div_add_lcm 2 3 1 ⟨1, rfl⟩ (by decide) ⟨1, rfl⟩
    (by decide) (by decide)
  have hL : (Icc 1 2 : Finset ℕ).lcm id = 2 := by decide
  have hA : ((2 : ℕ) : ℚ) * (∑ j ∈ Icc 1 2, (Nat.totient j : ℚ) / j) -
      (∑ j ∈ Icc 1 2, (Nat.totient j : ℚ)) = 1 := by decide +kernel
  dsimp only at h
  rw [hL, hA] at h
  norm_num at h
  exact h
