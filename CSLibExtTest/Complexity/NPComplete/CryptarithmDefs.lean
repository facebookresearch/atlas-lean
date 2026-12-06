/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CryptarithmDefs

namespace MetaMathlibExt.Complexity.NPComplete.Cryptarithm

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : CryptarithmInstance) :
    cryptarithmDec (bitEncode i) = true ↔ WellFormed i ∧ CryptarithmFeasible i := by
  simp [cryptarithmDec, bitDecode_bitEncode]

/-- The puzzle `x + y = y` in base `3`. -/
private abbrev sum3 : CryptarithmInstance := (3, [0], [1], [1])

/-- The puzzle `x + x = y` in base `2`. -/
private abbrev double2 : CryptarithmInstance := (2, [0], [0], [1])

/-- A one-letter word is worth its digit. -/
private theorem wordValue_single (b : ℕ) (f : ℕ → ℕ) (x : ℕ) : wordValue b f [x] = f x := by
  simp [wordValue]

/-- With `x = 0` and `y = 1`, `x + y = y` holds in base `3`; the digit `2` stays unused, as an
injective assignment allows. -/
private theorem sum3_feasible : CryptarithmFeasible sum3 := by
  refine ⟨fun x => x, fun x hx => ?_, fun x _ y _ h => h, by simp [wordValue_single]⟩
  show x < 3
  simp [letters] at hx
  omega

/-- In base `2`, `x + x = y` forces `y = 2x`, which is `0` or `2`: `0` repeats `x`, and `2` is not a
digit. -/
private theorem double2_not_feasible : ¬ CryptarithmFeasible double2 := by
  rintro ⟨f, hlt, hinj, hsum⟩
  simp only [wordValue_single] at hsum
  have h0 : f 0 < 2 := hlt 0 (by simp [letters])
  have h1 : f 1 < 2 := hlt 1 (by simp [letters])
  have hne : f 0 ≠ f 1 := fun h => absurd (hinj (by simp [letters]) (by simp [letters]) h)
    (by decide)
  omega

/-- The decision problem accepts `x + y = y` in base `3`. -/
example : cryptarithmDec (bitEncode sum3) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed letters; decide, sum3_feasible⟩

/-- It rejects `x + x = y` in base `2`, a well-formed puzzle. -/
example : WellFormed double2 ∧ cryptarithmDec (bitEncode double2) = false :=
  ⟨by unfold WellFormed letters; decide, by
    simp [cryptarithmDec, bitDecode_bitEncode, double2_not_feasible]⟩

/-- It rejects `x + x = x` in base `1`: the digit `0` solves it, and only the requirement of a
base of at least `2` rejects it. -/
example : CryptarithmFeasible ((1, [0], [0], [0]) : CryptarithmInstance) ∧
    cryptarithmDec (bitEncode ((1, [0], [0], [0]) : CryptarithmInstance)) = false := by
  have hw : ¬ WellFormed ((1, [0], [0], [0]) : CryptarithmInstance) := fun h =>
    absurd h.1 (by decide)
  exact ⟨⟨fun _ => 0, fun _ _ => Nat.zero_lt_one, fun x hx y hy _ => by
    simp [letters] at hx hy; rw [hx, hy], by simp [wordValue_single]⟩, by
    simp [cryptarithmDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: an empty word. -/
example : ¬ WellFormed ((2, [], [0], [0]) : CryptarithmInstance) := by
  unfold WellFormed letters; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : cryptarithmDec [true] = false := by
  have h : bitDecode (α := CryptarithmInstance) [true] = none := rfl
  simp [cryptarithmDec, h]

end MetaMathlibExt.Complexity.NPComplete.Cryptarithm
