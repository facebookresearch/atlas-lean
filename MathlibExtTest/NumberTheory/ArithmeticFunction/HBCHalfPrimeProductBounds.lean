/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.HBCHalfPrimeProductBounds
import Mathlib.Tactic.NormNum

/-! # Tests for the product bounds for prime tuples at $1/2$ -/

open MetaMathlibExt Finset

namespace HBCHalfPrimeProductBoundsTest

/-- The primes from `5` to `23`, indexed from `1`. -/
private def primesFrom5 (i : ℕ) : ℕ := ([0, 5, 7, 11, 13, 17, 19, 23] : List ℕ).getD i 0

-- The primes from 5 to 23 take the product of `1 - 1/p` below 1/2 exactly at 23,
-- so the first bound applies to their product.
example : ∏ i ∈ Icc 1 7, (primesFrom5 i : ℝ) ≤
    Real.sqrt (8 / (3 : ℝ) ^ ((7 : ℝ) / 8)) ^ 2 ^ 7 -
      Real.sqrt (8 / (3 : ℝ) ^ ((7 : ℝ) / 8)) ^ 2 ^ (7 - 1) :=
  (hbcAdmissible_half_prime_prod_le_of_five_le 7 primesFrom5 (by decide) (by decide +kernel)
    (by rw [show Icc 1 7 = {1, 2, 3, 4, 5, 6, 7} by decide]; norm_num [primesFrom5])
    (by rw [show Icc 1 (7 - 1) = {1, 2, 3, 4, 5, 6} by decide]; norm_num [primesFrom5])
    (by decide)).1

/-- The primes from `7` to `61`, indexed from `1`. -/
private def primesFrom7 (i : ℕ) : ℕ :=
  ([0, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).getD i 0

-- The primes from 7 to 61 cross 1/2 at 61; a first prime in [6, 18) gives the second bound.
example : ∏ i ∈ Icc 1 15, (primesFrom7 i : ℝ) ≤
    Real.sqrt (12 / (5 : ℝ) ^ ((15 : ℝ) / 16)) ^ 2 ^ 15 -
      Real.sqrt (12 / (5 : ℝ) ^ ((15 : ℝ) / 16)) ^ 2 ^ (15 - 1) :=
  (hbcAdmissible_half_prime_prod_le_of_five_le 15 primesFrom7 (by decide) (by decide +kernel)
    (by
      rw [show Icc 1 15 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15} by decide]
      norm_num [primesFrom7])
    (by
      rw [show Icc 1 (15 - 1) = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14} by decide]
      norm_num [primesFrom7])
    (by decide)).2.1 (by decide) (by decide)

-- Stone's square-root bound for the HBC-admissible tuple `(3, 4)` at `1/2` attains equality.
example : (3 : ℝ) * 4 ≤ 2 ^ 4 - 2 ^ 2 := by
  have h := MetaMathlibExt.hbcAdmissible_prod_le_sqrt 1 1 2
    (by decide) (by decide) (by decide) (by decide) (fun i => i + 2)
    (by decide) (fun i _ _ => by omega)
    (by norm_num [Finset.prod_Icc_succ_top])
    (by norm_num)
  convert h using 1 <;> norm_num [Finset.prod_Icc_succ_top]

-- The sharper first-prime-five bound also applies to the crossing at 23.
example : ∏ i ∈ Icc 1 7, (primesFrom5 i : ℝ) ≤
    Real.sqrt (8 / (3 : ℝ) ^ ((31 : ℝ) / 32)) ^ 2 ^ 7 -
      Real.sqrt (8 / (3 : ℝ) ^ ((31 : ℝ) / 32)) ^ 2 ^ (7 - 1) :=
  hbcAdmissible_half_prime_prod_le_of_eq_five 7 primesFrom5 (by decide) (by decide +kernel)
    (by rw [show Icc 1 7 = {1, 2, 3, 4, 5, 6, 7} by decide]; norm_num [primesFrom5])
    (by rw [show Icc 1 (7 - 1) = {1, 2, 3, 4, 5, 6} by decide]; norm_num [primesFrom5])
    (by decide)

-- At 1/2, (3, 4) agrees with the calibrating sequence and attains the full-prefix bound.
example :
    (∏ i ∈ Icc 1 2, (1 - 1 / ((i + 2 : ℕ) : ℝ))) = 1 / 2 ∧
      (1 : ℝ) / 2 < (∏ i ∈ Icc 1 1, (1 - 1 / ((i + 2 : ℕ) : ℝ))) ∧
      (∏ i ∈ Icc 1 2, ((i + 2 : ℕ) : ℝ)) =
        (∏ i ∈ Icc 1 2, if i < 2 then 1 + (2 : ℝ) ^ 2 ^ (i - 1) else 2 ^ 2 ^ (2 - 1)) ∧
      (∏ i ∈ Icc 1 2, ((i + 2 : ℕ) : ℝ)) = (2 : ℝ) ^ 4 - 2 ^ 2 := by
  rw [show Icc 1 2 = {1, 2} by decide]
  norm_num [prod_insert]

-- At 3/5, (3, 10) crosses at the second term but only the first prefix is dominated.
-- The bound in this branch is 575/4, as (5√2/2)² = 25/2.
example :
    let y : ℕ → ℕ := fun i => if i = 1 then 3 else 10
    let n : ℕ → ℝ := fun i => if i < 2 then 1 + (5 / 2) ^ 2 ^ (i - 1) else (5 / 2) ^ 2
    (∏ i ∈ Icc 1 2, (1 - 1 / (y i : ℝ))) = 3 / 5 ∧
      (3 : ℝ) / 5 < (∏ i ∈ Icc 1 1, (1 - 1 / (y i : ℝ))) ∧
      (∏ i ∈ Icc 1 1, (y i : ℝ)) ≤ (∏ i ∈ Icc 1 1, n i) ∧
      (∏ i ∈ Icc 1 2, n i) < (∏ i ∈ Icc 1 2, (y i : ℝ)) ∧
      3 * (∏ i ∈ Icc 1 2, (y i : ℝ)) ≤
        ((5 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ)) ^ 4 -
          ((5 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
  intro y n
  have hs : ((5 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (25 : ℝ) / 2 := by
    rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hf : ((5 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ)) ^ 4 = ((25 : ℝ) / 2) ^ 2 := by
    change ((5 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 * 2 : ℕ) = _
    rw [pow_mul, hs]
  rw [hf, hs, show Icc 1 2 = {1, 2} by decide]
  norm_num [y, n, prod_insert]

-- The singleton (2) at 3/5 needs the exterior factor d = 2 in the full-prefix branch.
example : (3 : ℝ) * 2 ≤ 2 * ((5 / 2 : ℝ) ^ 2 - 5 / 2) ∧
    (5 / 2 : ℝ) ^ 2 - 5 / 2 < 3 * 2 := by
  norm_num

-- A client can supply a concrete maximal prefix and take the corresponding bound.
example : (∏ i ∈ Icc 1 2, ((i + 2 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ 4 - 2 ^ 2 := by
  have h := hbcAdmissible_exists_prefix_le_and_prod_le 1 1 2 (by decide) (by decide) (by decide)
    (by decide) (fun i => i + 2) (by decide) (fun i _ _ => by omega)
    (by rw [show Icc 1 2 = {1, 2} by decide]; norm_num [prod_insert]) (by norm_num)
  have hfull := h.2 2 (by decide)
    (by rw [show Icc 1 2 = {1, 2} by decide]; norm_num [prod_insert])
    (by intro j hj hj'; exact (not_lt_of_ge (mem_Icc.mp hj).2 hj').elim)
  norm_num at hfull ⊢
  exact hfull

end HBCHalfPrimeProductBoundsTest
