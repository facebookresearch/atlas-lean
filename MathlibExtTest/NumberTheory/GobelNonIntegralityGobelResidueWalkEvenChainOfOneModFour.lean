/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GobelNonIntegralityGobelResidueWalkEvenChainOfOneModFour
import Mathlib.Tactic.NormNum.LegendreSymbol

namespace MathlibExtTest.NumberTheory.GobelNonIntegralityGobelResidueWalkEvenChainOfOneModFour

open MetaMathlibExt

-- Meeting at 4 forces the zigzag switch before 4,
-- so the two walks agree at 5 and at 13.
example : gobelResidueWalk 13 10 5 = gobelResidueWalk 13 12 5 ∧
    gobelResidueWalk 13 10 13 = gobelResidueWalk 13 12 13 := by
  have h1A := gobelResidueWalk_one 13 10
  have h2A : gobelResidueWalk 13 10 2 = 11 := by
    rw [gobelResidueWalk_succ_of_between 13 10 1 (by decide) (by rw [h1A]; decide), h1A]
    norm_num
  have h3A : gobelResidueWalk 13 10 3 = 12 := by
    rw [gobelResidueWalk_succ_of_between 13 10 2 (by decide) (by rw [h2A]; decide), h2A]
    norm_num
  have h4A : gobelResidueWalk 13 10 4 = 13 := by
    rw [gobelResidueWalk_succ_of_between 13 10 3 (by decide) (by rw [h3A]; decide), h3A]
    norm_num
  have h1B := gobelResidueWalk_one 13 12
  have h2B : gobelResidueWalk 13 12 2 = 13 := by
    rw [gobelResidueWalk_succ_of_between 13 12 1 (by decide) (by rw [h1B]; decide), h1B]
    norm_num
  have h3B : gobelResidueWalk 13 12 3 = 13 :=
    gobelResidueWalk_succ_of_eq_prime 13 12 2 (by decide) h2B
  have h4B : gobelResidueWalk 13 12 4 = 13 :=
    gobelResidueWalk_succ_of_eq_prime 13 12 3 (by decide) h3B
  have hzig := gobelResidueWalk_even_chain_of_one_mod_four 13 (by decide) (by decide)
    10 ⟨5, rfl⟩ (by decide)
  have hmeet : ((gobelResidueWalk 13 10 4 : ℕ) : ℤ) =
      ((gobelResidueWalk 13 12 4 : ℕ) : ℤ) := by
    norm_num [h4A, h4B]
  have htail (n : ℕ) (hn : 4 ≤ n) (hn13 : n ≤ 13) :
      gobelResidueWalk 13 10 n = gobelResidueWalk 13 12 n := by
    have heq : ((gobelResidueWalk 13 10 n : ℕ) : ℤ) =
        ((gobelResidueWalk 13 12 n : ℕ) : ℤ) :=
      hzig.eq_of_eq (by decide : 1 ≤ 4) hn hn13 hmeet
    exact_mod_cast heq
  exact ⟨htail 5 (by decide) (by decide), htail 13 (by decide) le_rfl⟩

-- Meeting at 2 with the interior value 5 forces the zigzag switch before 2,
-- so the two walks agree at 7, where the lower walk has value 2.
example : gobelResidueWalk 13 4 7 = gobelResidueWalk 13 6 7 ∧
    gobelResidueWalk 13 6 7 = 2 := by
  have h1A := gobelResidueWalk_one 13 4
  have h2A : gobelResidueWalk 13 4 2 = 5 := by
    rw [gobelResidueWalk_succ_of_between 13 4 1 (by decide) (by rw [h1A]; decide), h1A]
    norm_num
  have h3A : gobelResidueWalk 13 4 3 = 6 := by
    rw [gobelResidueWalk_succ_of_between 13 4 2 (by decide) (by rw [h2A]; decide), h2A]
    norm_num
  have h4A : gobelResidueWalk 13 4 4 = 5 := by
    rw [gobelResidueWalk_succ_of_between 13 4 3 (by decide) (by rw [h3A]; decide), h3A]
    norm_num
  have h5A : gobelResidueWalk 13 4 5 = 4 := by
    rw [gobelResidueWalk_succ_of_between 13 4 4 (by decide) (by rw [h4A]; decide), h4A]
    norm_num
  have h6A : gobelResidueWalk 13 4 6 = 3 := by
    rw [gobelResidueWalk_succ_of_between 13 4 5 (by decide) (by rw [h5A]; decide), h5A]
    norm_num
  have h7A : gobelResidueWalk 13 4 7 = 2 := by
    rw [gobelResidueWalk_succ_of_between 13 4 6 (by decide) (by rw [h6A]; decide), h6A]
    norm_num
  have h1B := gobelResidueWalk_one 13 6
  have h2B : gobelResidueWalk 13 6 2 = 5 := by
    rw [gobelResidueWalk_succ_of_between 13 6 1 (by decide) (by rw [h1B]; decide), h1B]
    norm_num
  have hzig := gobelResidueWalk_even_chain_of_one_mod_four 13 (by decide) (by decide)
    4 ⟨2, rfl⟩ (by decide)
  have hmeet : ((gobelResidueWalk 13 4 2 : ℕ) : ℤ) =
      ((gobelResidueWalk 13 6 2 : ℕ) : ℤ) := by
    norm_num [h2A, h2B]
  have h7eq : gobelResidueWalk 13 4 7 = gobelResidueWalk 13 6 7 := by
    have heq : ((gobelResidueWalk 13 4 7 : ℕ) : ℤ) =
        ((gobelResidueWalk 13 6 7 : ℕ) : ℤ) :=
      hzig.eq_of_eq (by decide : 1 ≤ 2) (by decide : 2 ≤ 7) (by decide : 7 ≤ 13) hmeet
    exact_mod_cast heq
  exact ⟨h7eq, h7eq.symm.trans h7A⟩

-- The zigzag comparison supplies the `≤` half of the strict inequalities
-- at 1, 2 and 3; the computed values supply the `≠` half.
example : (gobelResidueWalk 13 10 1 : ℤ) < gobelResidueWalk 13 12 1 ∧
    (gobelResidueWalk 13 10 2 : ℤ) < gobelResidueWalk 13 12 2 ∧
    (gobelResidueWalk 13 10 3 : ℤ) < gobelResidueWalk 13 12 3 := by
  have h1A := gobelResidueWalk_one 13 10
  have h2A : gobelResidueWalk 13 10 2 = 11 := by
    rw [gobelResidueWalk_succ_of_between 13 10 1 (by decide) (by rw [h1A]; decide), h1A]
    norm_num
  have h3A : gobelResidueWalk 13 10 3 = 12 := by
    rw [gobelResidueWalk_succ_of_between 13 10 2 (by decide) (by rw [h2A]; decide), h2A]
    norm_num
  have h1B := gobelResidueWalk_one 13 12
  have h2B : gobelResidueWalk 13 12 2 = 13 := by
    rw [gobelResidueWalk_succ_of_between 13 12 1 (by decide) (by rw [h1B]; decide), h1B]
    norm_num
  have h3B : gobelResidueWalk 13 12 3 = 13 :=
    gobelResidueWalk_succ_of_eq_prime 13 12 2 (by decide) h2B
  have hzig := gobelResidueWalk_even_chain_of_one_mod_four 13 (by decide) (by decide)
    10 ⟨5, rfl⟩ (by decide)
  have hlt1 : ((gobelResidueWalk 13 10 1 : ℕ) : ℤ) < gobelResidueWalk 13 12 1 :=
    lt_of_le_of_ne (hzig.le (n := 1) (by decide) (by decide)) (by norm_num [h1A, h1B])
  have hlt2 : ((gobelResidueWalk 13 10 2 : ℕ) : ℤ) < gobelResidueWalk 13 12 2 :=
    lt_of_le_of_ne (hzig.le (n := 2) (by decide) (by decide)) (by norm_num [h2A, h2B])
  have hlt3 : ((gobelResidueWalk 13 10 3 : ℕ) : ℤ) < gobelResidueWalk 13 12 3 :=
    lt_of_le_of_ne (hzig.le (n := 3) (by decide) (by decide)) (by norm_num [h3A, h3B])
  exact ⟨hlt1, hlt2, hlt3⟩

example : IsZigzagBelow 13 (fun n => gobelResidueWalk 13 10 n)
    (fun n => gobelResidueWalk 13 12 n) :=
  gobelResidueWalk_even_chain_of_one_mod_four 13 (by decide) (by decide)
    10 ⟨5, rfl⟩ (by decide)

end MathlibExtTest.NumberTheory.GobelNonIntegralityGobelResidueWalkEvenChainOfOneModFour
