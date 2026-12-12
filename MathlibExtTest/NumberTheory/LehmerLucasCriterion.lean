/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LehmerLucasCriterion

example : Nat.Prime 7 := by
  apply (Nat.prime_iff_lucas_separate (by decide : 1 < 7)).mpr
  intro p hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  rcases (Nat.prime_of_mem_primeFactors hp).dvd_mul.mp (show p ∣ 2*3 from hd) with h | h
  · have := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) Nat.prime_two).mp h
    subst p; exact ⟨6, by decide, by decide⟩
  · have := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) Nat.prime_three).mp h
    subst p; exact ⟨2, by decide, by decide⟩
