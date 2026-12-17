/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DecimalFibonacciWordEleven
import Mathlib.Tactic

-- Check the concatenation order, not merely a table of residues.
example : Nat.decimalFibWord 4 = [1, 0, 1, 1, 0] := rfl

example : IsLeast {n : ℕ | 1 < n ∧ 11 ∣ Nat.ofDigits 10 (Nat.decimalFibWord (n - 1)).reverse} 7 := by
  constructor
  · exact ⟨by decide, (Nat.eleven_dvd_decimalFibWord_iff (by decide)).mpr (by decide)⟩
  · rintro n ⟨hn, h⟩
    have := (Nat.eleven_dvd_decimalFibWord_iff (by omega)).mp h
    omega
