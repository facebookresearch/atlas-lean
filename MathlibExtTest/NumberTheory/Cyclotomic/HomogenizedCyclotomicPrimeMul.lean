/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.RingTheory.Multiplicity
import MathlibExt.NumberTheory.Cyclotomic.HomogenizedCyclotomicPrimeMul

/-! # Tests for homogenized cyclotomic values at prime multiples and their 2-adic valuation -/

open MetaMathlibExt

-- At index four the second argument can vanish.
example (a : ℤ) : homogenizedCyclotomic 4 a 0 = a ^ 2 := by
  simpa [homogenizedCyclotomic_two] using
    (homogenizedCyclotomic_prime_mul Nat.prime_two (by decide : 0 < 2) a 0).1 (by decide)

-- The product identity allows negative arguments.
example : homogenizedCyclotomic 6 (-5) 2 * homogenizedCyclotomic 2 (-5) 2 = -117 := by
  rw [(homogenizedCyclotomic_prime_mul Nat.prime_three (by decide : 0 < 2) (-5) 2).2
    (by decide), homogenizedCyclotomic_two]
  norm_num

-- With opposite arguments the factor of index two in the product vanishes.
example (a : ℤ) : homogenizedCyclotomic 6 a (-a) * homogenizedCyclotomic 2 a (-a) = 0 := by
  rw [(homogenizedCyclotomic_prime_mul Nat.prime_three (by decide : 0 < 2) a (-a)).2
    (by decide), homogenizedCyclotomic_two]
  ring

-- Compute a concrete valuation by checking two successive powers of `2`.
private theorem valuation_of_exact_power (m k : ℕ) (hd : 2 ^ k ∣ m)
    (hnd : ¬ 2 ^ (k + 1) ∣ m) : padicValInt 2 (m : ℤ) = k := by
  rw [padicValInt.of_nat]
  exact multiplicity_eq_of_dvd_of_not_dvd hd hnd

-- Indices one and two: evaluate both sides without the valuation theorem under test.
example : padicValInt 2 (homogenizedCyclotomic 1 3 1) = 1 ∧
    padicValInt 2 ((3 : ℤ) - 1) = 1 := by
  constructor
  · rw [homogenizedCyclotomic_one]
    exact valuation_of_exact_power 2 1 (by decide) (by decide)
  · exact valuation_of_exact_power 2 1 (by decide) (by decide)

example : padicValInt 2 (homogenizedCyclotomic 2 3 1) = 2 ∧
    padicValInt 2 ((3 : ℤ) + 1) = 2 := by
  constructor
  · rw [homogenizedCyclotomic_two]
    exact valuation_of_exact_power 4 2 (by decide) (by decide)
  · exact valuation_of_exact_power 4 2 (by decide) (by decide)

open Polynomial in
example : padicValInt 2 (homogenizedCyclotomic 3 3 1) = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h : homogenizedCyclotomic 3 3 1 = 13 := by
    rw [homogenizedCyclotomic_one_right, cyclotomic_prime]
    norm_num [Finset.sum_range_succ]
  rw [h]
  exact valuation_of_exact_power 13 0 (by decide) (by decide)

open Polynomial in
example : padicValInt 2 (homogenizedCyclotomic 4 3 1) = 1 := by
  have h : homogenizedCyclotomic 4 3 1 = 10 := by
    rw [homogenizedCyclotomic_one_right, show (4 : ℕ) = 2 ^ (1 + 1) by decide,
      cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
    norm_num [Finset.sum_range_succ]
  rw [h]
  exact valuation_of_exact_power 10 1 (by decide) (by decide)

example : padicValInt 2 (homogenizedCyclotomic 6 3 1) = 0 := by
  have hm := (homogenizedCyclotomic_prime_mul Nat.prime_three (by decide : 0 < 2) 3 1).2
    (by decide)
  have h : homogenizedCyclotomic 6 3 1 = 7 := by
    norm_num [homogenizedCyclotomic_two] at hm
    omega
  rw [h]
  exact valuation_of_exact_power 7 0 (by decide) (by decide)

open Polynomial in
example : padicValInt 2 (homogenizedCyclotomic 8 3 1) = 1 := by
  have h : homogenizedCyclotomic 8 3 1 = 82 := by
    rw [homogenizedCyclotomic_one_right, show (8 : ℕ) = 2 ^ (2 + 1) by decide,
      cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
    norm_num [Finset.sum_range_succ]
  rw [h]
  exact valuation_of_exact_power 82 1 (by decide) (by decide)

-- A client of the public statement at a higher power of `2`.
example : padicValInt 2 (homogenizedCyclotomic 8 3 1) = 1 :=
  (padicValInt_two_homogenizedCyclotomic (a := 3) (b := 1) (n := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.1
    ⟨3, by decide, by decide⟩
