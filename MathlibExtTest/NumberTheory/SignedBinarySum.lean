/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SignedBinarySum

/-!
# Tests for signed binary sums
-/

namespace MetaMathlibExt

-- The representation -9 = 1 + 2 - 4 - 8 gives a signed sum of -10.
example : ∃ k : ℕ, 1 ≤ k ∧ IsSignedPowTwoSum 1 1 k (-10) := by
  exact ⟨3, by decide, (isSignedPowTwoSum_iff 1 1 3 (by decide) (by decide) _).mpr
    (by decide)⟩

-- The empty sum gives zero, but no nonempty signed sum starting at exponent one does.
example : IsSignedPowTwoSum 1 1 0 0 :=
  isSignedPowTwoSum_iff_exists_bits.mpr ⟨0, by decide, by decide⟩

example (k : ℕ) (hk : 1 ≤ k) : ¬ IsSignedPowTwoSum 1 1 k 0 := by
  intro h
  have hmod := ((isSignedPowTwoSum_iff 1 1 k le_rfl hk 0).mp h).2.2
  have hpow : (2 : ℤ) ∣ (2 : ℤ) ^ (k - 1 + 1) := by
    rw [pow_succ]
    exact dvd_mul_left _ _
  rw [Int.modEq_iff_dvd, sub_zero] at hmod
  change (4 : ℤ) ∣ -2 * (2 ^ (k - 1 + 1) - 1) at hmod
  omega

-- A single binary place realizes exactly the two endpoints.
example (n : ℤ) : IsSignedPowTwoSum 2 2 2 n ↔ n = -4 ∨ n = 8 := by
  rw [isSignedPowTwoSum_iff 2 2 2 (by decide) (by decide)]
  change (-4 ≤ n ∧ n ≤ 8 ∧ n % 12 = 8) ↔ _
  omega

-- On two places the interval is [-12, 24], with step 12.
example : IsSignedPowTwoSum 2 2 3 0 := by
  exact (isSignedPowTwoSum_iff 2 2 3 (by decide) (by decide) 0).mpr (by decide)

example : ¬ IsSignedPowTwoSum 2 2 3 4 := by
  rw [isSignedPowTwoSum_iff 2 2 3 (by decide) (by decide)]
  decide

-- Extending 5 · 2² to three places gives -2² + 5 · 2³ - 2⁴.
example : IsSignedPowTwoSum 5 2 4 20 := by
  refine isSignedPowTwoSum_extend 5 2 2 2 (by decide) (by decide +kernel) (by decide +kernel) 20 ?_
  exact (isSignedPowTwoSum_iff 5 2 2 (by decide) (by decide) _).mpr (by decide)

-- With odd m + 1, even an initially empty interval can extend to a nonempty sum for zero.
example : IsSignedPowTwoSum 2 1 2 0 := by
  refine isSignedPowTwoSum_extend 2 1 0 2 (by decide) (by decide +kernel) (by decide +kernel) 0 ?_
  exact isSignedPowTwoSum_iff_exists_bits.mpr ⟨0, by decide, by decide⟩

private theorem isSPerfect_five_twentyEight : IsSPerfect {-1, 5} 28 := by
  apply (isSPerfect_iff _ _).mpr
  refine ⟨by decide, fun d => if d = 2 ∨ d = 7 then 5 else -1, ?_, by decide⟩
  intro d _
  dsimp only
  split_ifs <;> simp

-- For m = 5, the odd modulus is 3. The gap of two is allowed: both 28 and 112 have
-- signed divisor certificates, with positive coefficients at {2, 7} and {4, 7, 14, 16}.
example : IsSPerfect {-1, 5} 28 ∧ IsSPerfect {-1, 5} 112 ∧ (2 : ℤ) ^ 2 ≡ 1 [ZMOD 3] := by
  refine ⟨isSPerfect_five_twentyEight, ?_, by decide⟩
  apply (isSPerfect_iff _ _).mpr
  refine ⟨by decide, fun d => if d ∈ ({4, 7, 14, 16} : Finset ℕ) then 5 else -1, ?_, ?_⟩
  · intro d _
    dsimp only
    split_ifs <;> simp
  · have hD : (112 : ℤ).natAbs.properDivisors.erase 1 = {2, 4, 7, 8, 14, 16, 28, 56} := by
      decide
    rw [hD]
    decide

-- A gap of one is forbidden: the proper divisors greater than one of 56 sum to 63,
-- so a presentation would require 56 - 1 + 63 to be divisible by 6.
example : ¬ IsSPerfect {-1, 5} 56 ∧ ¬ (2 : ℤ) ≡ 1 [ZMOD 3] := by
  refine ⟨?_, by decide⟩
  intro h
  obtain ⟨-, c, hc, heq⟩ := (isSPerfect_iff _ _).mp h
  let D := (56 : ℤ).natAbs.properDivisors.erase 1
  have hdiv : (6 : ℤ) ∣ ∑ d ∈ D, (c d + 1) * d := by
    refine Finset.dvd_sum fun d hd => ?_
    rcases (show c d = -1 ∨ c d = 5 by simpa using hc d hd) with hh | hh
    · simp [hh]
    · rw [hh]
      exact dvd_mul_right (6 : ℤ) _
  have hsum : ∑ d ∈ D, (d : ℤ) = 63 := by decide
  simp only [add_mul, one_mul, Finset.sum_add_distrib, hsum] at hdiv
  change 56 = 1 + ∑ d ∈ D, c d * (d : ℤ) at heq
  omega

-- Client applications in both directions, using the independently checked starting value.
example : IsSPerfect {-1, 5} 112 := by
  exact (isSPerfect_neg_one_two_pow_mul_prime_iff 5 (by decide) 7 (by decide) (by decide)).2
    2 2 (by decide +kernel) isSPerfect_five_twentyEight (by decide +kernel)

example (h : IsSPerfect {-1, 5} 112) : (2 : ℤ) ^ 2 ≡ 1 [ZMOD 3] := by
  have hq : ((5 + 1) / 2 ^ ((5 + 1 : ℕ).factorization 2) : ℤ) = 3 := by decide +kernel
  rw [← hq]
  exact (isSPerfect_neg_one_two_pow_mul_prime_iff 5 (by decide) 7 (by decide) (by decide)).1
    2 2 (by decide) (by decide) isSPerfect_five_twentyEight h

-- Independently verify an explicit signed-divisor presentation of 160.
-- The positive coefficients are at 16, 20, 32, 40, 80; all other proper divisors above one
-- carry coefficient -1.
example : IsSPerfect {-1, 1} 160 := by
  apply (isSPerfect_iff _ _).mpr
  refine ⟨by decide, fun d => if d ∈ ({16, 20, 32, 40, 80} : Finset ℕ) then 1 else -1, ?_, ?_⟩
  · intro d _
    dsimp only
    split_ifs <;> simp
  · have hD : (160 : ℤ).natAbs.properDivisors.erase 1 = {2, 4, 5, 8, 10, 16, 20, 32, 40, 80} := by
      decide
    rw [hD]
    decide

-- At m = 1 and α = 2 the odd part of m + 1 is one; the prime p = 5 qualifies.
example : ∃ k : ℕ, 2 ≤ k ∧ IsSPerfect {-1, 1} ((2 : ℤ) ^ k * 5) := by
  exact exists_isSPerfect_neg_one_two_pow_mul_prime 1 2 5 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)

end MetaMathlibExt
