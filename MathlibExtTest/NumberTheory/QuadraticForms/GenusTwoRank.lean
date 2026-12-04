/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.GenusTwoRank

/-!
# Tests for the elements of order dividing two in the form class group
-/

set_option autoImplicit false

@[expose] public section

namespace GenusTwoRankTest

open MetaMathlibExt

/-- $-15$ is a fundamental discriminant. -/
theorem isFundamental_neg_fifteen :
    ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant (-15) := by
  refine ⟨by norm_num, Or.inl ⟨?_, by norm_num⟩⟩
  rw [← Int.squarefree_natAbs, show (-15 : ℤ).natAbs = 3 * 5 by rfl]
  exact Nat.squarefree_mul_iff.2 ⟨by norm_num, Nat.prime_three.squarefree,
    Nat.prime_five.squarefree⟩

/-- $-15 = -3 \cdot 5$ has two prime factors, so $2 \mid h(-15)$. -/
example : 2 ∣ gaussClassNumber (-15) := by
  have h := two_pow_dvd_gaussClassNumber isFundamental_neg_fifteen
  have hω : (-15 : ℤ).natAbs.primeFactors.card = 2 := by
    rw [show (-15 : ℤ).natAbs = 3 * 5 by rfl,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.prime_three.primeFactors, Nat.prime_five.primeFactors]
    decide
  rwa [hω] at h

example : 1 ≤ padicValNat 2 (gaussClassNumber (-15)) := by
  have h := card_primeFactors_sub_one_le_padicValNat_gaussClassNumber isFundamental_neg_fifteen
  have hω : (-15 : ℤ).natAbs.primeFactors.card = 2 := by
    rw [show (-15 : ℤ).natAbs = 3 * 5 by rfl,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.prime_three.primeFactors, Nat.prime_five.primeFactors]
    decide
  rw [hω] at h
  exact h

local instance : Fact (¬ IsSquare (-12 : ℤ)) := ⟨by rintro ⟨r, hr⟩; nlinarith [mul_self_nonneg r]⟩
local instance : Fact ((-12 : ℤ) % 4 = 0 ∨ (-12 : ℤ) % 4 = 1) := ⟨by decide⟩
local instance : Fact (¬ IsSquare (-32 : ℤ)) := ⟨by rintro ⟨r, hr⟩; nlinarith [mul_self_nonneg r]⟩
local instance : Fact ((-32 : ℤ) % 4 = 0 ∨ (-32 : ℤ) % 4 = 1) := ⟨by decide⟩

/-- At $D = -12 \equiv 4 \pmod{16}$, the form class group has exactly one element of order dividing
$2$: $2^{\omega(D) - 2} = 1$, as $12 = 2^2 \cdot 3$. -/
example : Nat.card (twoTorsion (D := -12) (by norm_num)) = 1 := by
  rw [(nat_card_twoTorsion (D := -12) (by norm_num)).2.1 (by decide),
    show (-12 : ℤ).natAbs = 2 ^ 2 * 3 by rfl, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two, Nat.prime_three.primeFactors]
  decide

/-- At $D = -32 \equiv 0 \pmod{32}$, the form class group has exactly two elements of order
dividing $2$: $2^{\omega(D)} = 2$, as $32 = 2^5$. -/
example : Nat.card (twoTorsion (D := -32) (by norm_num)) = 2 := by
  rw [(nat_card_twoTorsion (D := -32) (by norm_num)).1 (by decide),
    show (-32 : ℤ).natAbs = 2 ^ 5 by rfl, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two]
  decide

#check @nat_card_posDefSubgroup_twoTorsion
#check @nat_card_twoTorsion
#check @mk_eq_inv_iff
#check @two_pow_dvd_gaussClassNumber
#check @card_primeFactors_sub_one_le_padicValNat_gaussClassNumber

end GenusTwoRankTest
