/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SumSquares.UnorderedCounts

-- The four axis points (±5,0) and (0,±5) are not right triangles.
example : Nat.card {z : ℕ × ℕ // 0 < z.1 ∧ z.1 < z.2 ∧ z.1 ^ 2 + z.2 ^ 2 = 5 ^ 2} = 1 := by
  rw [SumSquares.card_triangles_with_hypotenuse (by decide)]
  have J := SumSquares.representationNumber_two_jacobi_count (5 ^ 2) (by decide)
  change (_ : ℤ) = 4 * SumSquares.divChiSum (5 ^ 2) at J
  rw [SumSquares.divChiSum_prime_pow_split Nat.prime_five (by decide)] at J
  omega

-- On the diagonal at 2 the four signs give just one unordered pair, (1,1).
example : Nat.card {z : ℕ × ℕ // z.1 ≤ z.2 ∧ z.1 ^ 2 + z.2 ^ 2 = 2} = 1 := by
  classical
  have H := SumSquares.eight_mul_unordered_two_square_count (n := 2) (by decide)
  have hn : ¬∃ a : ℕ, a ^ 2 = 2 := by
    rintro ⟨a, ha⟩; exact Nat.prime_two.prime.not_isSquare ⟨a, by simpa [pow_two] using ha.symm⟩
  rw [ite_eq_right hn, ite_eq_left ⟨1, by decide⟩] at H
  have J := SumSquares.representationNumber_two_jacobi_count 2 (by decide)
  change (_ : ℤ) = 4 * SumSquares.divChiSum (2 ^ 1) at J
  rw [SumSquares.divChiSum_prime_pow_two] at J
  omega
