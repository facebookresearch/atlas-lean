/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SmoothNumberCountingPsi

/-!
# Tests for the smooth-number counting function

`Ψ(1, 1) = 1`: the integer `1` is counted (its largest prime factor is taken to be `1`), and `0`
is not. `Ψ(2, 2) = 2`: with `y = 2` prime, the integer `2` is counted, so the prime bound is
inclusive.
-/

namespace MetaMathlibExtTest.SmoothNumberCountingPsi

open MetaMathlibExt

example : smoothNumberCountingPsi 1 1 le_rfl le_rfl = 1 := by
  have h : Nat.smoothNumbersUpTo 1 2 = {1} := by
    ext n
    simp only [Nat.mem_smoothNumbersUpTo, Finset.mem_singleton]
    constructor
    · rintro ⟨hn, hs⟩
      have := Nat.ne_zero_of_mem_smoothNumbers hs
      omega
    · rintro rfl
      exact ⟨le_rfl, Nat.mem_smoothNumbers.mpr ⟨one_ne_zero, by simp⟩⟩
  simp [smoothNumberCountingPsi, h]

example : smoothNumberCountingPsi 2 2 one_le_two one_le_two = 2 := by
  have h : Nat.smoothNumbersUpTo 2 3 = {1, 2} := by
    ext n
    simp only [Nat.mem_smoothNumbersUpTo, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hn, hs⟩
      have := Nat.ne_zero_of_mem_smoothNumbers hs
      omega
    · rintro (rfl | rfl)
      · exact ⟨by norm_num, Nat.mem_smoothNumbers.mpr ⟨one_ne_zero, by simp⟩⟩
      · refine ⟨le_rfl, Nat.mem_smoothNumbers.mpr ⟨two_ne_zero, ?_⟩⟩
        simp [Nat.primeFactorsList_prime Nat.prime_two]
  simp [smoothNumberCountingPsi, Nat.floor_ofNat, h]

end MetaMathlibExtTest.SmoothNumberCountingPsi
