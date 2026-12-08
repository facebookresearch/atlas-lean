/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PancakeFlippingDefs

namespace MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : PancakeFlippingInstance) :
    pancakeFlippingDec (bitEncode i) = true ↔ WellFormed i ∧ PancakeFlippingFeasible i := by
  simp [pancakeFlippingDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := PancakeFlippingInstance

/-- A flip permutes the list. -/
private theorem flip_perm (r : ℕ) (s : List ℕ) : (flip r s).Perm s := by
  unfold flip
  exact ((List.reverse_perm _).append_right _).trans (by rw [List.take_append_drop])

/-- A sequence of flips permutes the list. -/
private theorem flips_perm (rs : List ℕ) (s : List ℕ) :
    (rs.foldl (fun x r => flip r x) s).Perm s := by
  induction rs generalizing s with
  | nil => exact List.Perm.refl _
  | cons r rs ih => exact (ih _).trans (flip_perm r s)

/-- A flip of length `r` reverses the first `r` pancakes. -/
example : flip 2 [3, 1, 2] = [1, 3, 2] ∧ flip 3 [3, 1, 2] = [2, 1, 3] := by decide

/-- The stack `2, 1` with one flip allowed. -/
private abbrev yes : PancakeFlippingInstance := ([2, 1], 1)

/-- The stack `2, 1` with no flip allowed. -/
private abbrev no : PancakeFlippingInstance := ([2, 1], 0)

/-- The decision problem accepts `yes`: one flip of length `2` sorts it. -/
example : pancakeFlippingDec (bitEncode yes) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, [2], by decide, by decide, by decide⟩

/-- Without a flip `2, 1` stays unsorted. -/
private theorem no_infeasible : ¬ PancakeFlippingFeasible no := by
  rintro ⟨rs, hlen, -, h⟩
  obtain rfl : rs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hlen)
  exact absurd h (by decide)

/-- It rejects the well-formed instance `no`. -/
example : WellFormed no ∧ pancakeFlippingDec (bitEncode no) = false :=
  ⟨by unfold WellFormed; decide, by simp [pancakeFlippingDec, bitDecode_bitEncode, no_infeasible]⟩

/-- Flips only permute, so a stack that is not a permutation of `1, …, n` is never sorted:
`2, 2` is malformed and infeasible. -/
example : ¬ WellFormed (([2, 2], 5) : Inst) ∧ ¬ PancakeFlippingFeasible (([2, 2], 5) : Inst) := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  rintro ⟨rs, -, -, h⟩
  have hp := flips_perm rs [2, 2]
  change rs.foldl (fun s r => flip r s) [2, 2] = [1, 2] at h
  rw [h] at hp
  exact absurd hp (by decide)

/-- The empty stack is sorted without a flip. -/
example : pancakeFlippingDec (bitEncode (([], 0) : Inst)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, [], le_rfl, by simp, rfl⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : pancakeFlippingDec [true] = false := by
  have h : bitDecode (α := PancakeFlippingInstance) [true] = none := rfl
  simp [pancakeFlippingDec, h]

end MetaMathlibExt.Complexity.NPComplete.PancakeFlipping
