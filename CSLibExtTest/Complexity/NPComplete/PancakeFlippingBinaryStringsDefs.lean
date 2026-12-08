/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PancakeFlippingBinaryStringsDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.PancakeFlippingBinaryStrings

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : PancakeFlippingBinaryStringsInstance) :
    pancakeFlippingBinaryStringsDec (bitEncode i) = true ↔
      WellFormed i ∧ PancakeFlippingBinaryStringsFeasible i := by
  simp [pancakeFlippingBinaryStringsDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := PancakeFlippingBinaryStringsInstance

open PancakeFlipping (flip)

/-- `01` to `10` with one flip allowed. -/
private abbrev yes : PancakeFlippingBinaryStringsInstance := ([0, 1], [1, 0], 1)

/-- `001` to `010` with one flip allowed. -/
private abbrev no : PancakeFlippingBinaryStringsInstance := ([0, 0, 1], [0, 1, 0], 1)

/-- The decision problem accepts `yes`: the flip of length `2` reverses `01`. -/
example : pancakeFlippingBinaryStringsDec (bitEncode yes) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, [2], by decide, by decide, by decide⟩

/-- No single flip turns `001` into `010`: the flips of length `1`, `2`, `3` give `001`, `001` and
`100`. -/
private theorem no_infeasible : ¬ PancakeFlippingBinaryStringsFeasible no := by
  rintro ⟨rs, hlen, hr, h⟩
  match rs, hlen with
  | [], _ => exact absurd h (by decide)
  | [r], _ =>
    obtain ⟨h1, h2⟩ := hr r (by simp)
    change r ≤ 3 at h2
    simp only [List.foldl_cons, List.foldl_nil] at h
    interval_cases r <;> exact absurd h (by decide)

/-- It rejects the well-formed instance `no`. -/
example : WellFormed no ∧ pancakeFlippingBinaryStringsDec (bitEncode no) = false :=
  ⟨by unfold WellFormed; decide,
    by simp [pancakeFlippingBinaryStringsDec, bitDecode_bitEncode, no_infeasible]⟩

/-- A string without a `1` is not fully binary and is malformed, although no flip is needed to
turn it into itself. -/
example : PancakeFlippingBinaryStringsFeasible (([0, 0], [0, 0], 1) : Inst) ∧
    pancakeFlippingBinaryStringsDec (bitEncode (([0, 0], [0, 0], 1) : Inst)) = false := by
  have hw : ¬ WellFormed (([0, 0], [0, 0], 1) : Inst) := by unfold WellFormed; decide
  exact ⟨⟨[], by decide, by simp, rfl⟩,
    by simp [pancakeFlippingBinaryStringsDec, bitDecode_bitEncode, hw]⟩

/-- The bound `0`, a symbol `2`, or a target that is no permutation of `s` is malformed. -/
example : ¬ WellFormed (([0, 1], [0, 1], 0) : Inst) ∧
    ¬ WellFormed (([0, 1, 2], [0, 1, 2], 1) : Inst) ∧
    ¬ WellFormed (([0, 1], [1, 1], 1) : Inst) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : pancakeFlippingBinaryStringsDec [true] = false := by
  have h : bitDecode (α := PancakeFlippingBinaryStringsInstance) [true] = none := rfl
  simp [pancakeFlippingBinaryStringsDec, h]

end MetaMathlibExt.Complexity.NPComplete.PancakeFlippingBinaryStrings
