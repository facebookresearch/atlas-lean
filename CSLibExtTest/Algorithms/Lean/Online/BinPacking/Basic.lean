/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Online.BinPacking.Basic
import Mathlib.Tactic.NormNum

namespace Cslib.Algorithms.Lean.Online.BinPacking

open MetaMathlibExt.Complexity.NPComplete.BinPacking (BinPackingFeasible)

private theorem repeated_items_pack : IsPacking [2, 2, 3] 5 [[3, 2], [2]] := by
  apply isPacking_iff.mpr
  refine ⟨?_, by simp⟩
  simpa using (List.perm_middle (a := 3) (l₁ := [2, 2]) (l₂ := [])).symm

-- Dropping either copy of 2 leaves only two items.
example : ¬ IsPacking [2, 2, 3] 5 [[2, 3]] := by
  intro h
  have hlen := (isPacking_iff.mp h).1.length_eq
  simp at hlen

-- Keeping all the items does not excuse an overloaded bin.
example : ¬ IsPacking [2, 2, 3] 5 [[2, 2, 3]] := by
  intro h
  have hcap := (isPacking_iff.mp h).2 [2, 2, 3] (by simp)
  norm_num at hcap

example : BinPackingFeasible ([2, 2, 3], 5, 2) :=
  binPackingFeasible_iff_exists.mpr ⟨_, rfl, repeated_items_pack⟩

private theorem repeated_items_fit : ∀ a ∈ ([2, 2, 3] : List ℕ), a ≤ 5 := by simp

-- A two-bin witness gives the upper bound; a direct check rules out zero and one bins.
example : optBins [2, 2, 3] 5 repeated_items_fit = 2 := by
  apply le_antisymm
  · simpa using optBins_le repeated_items_fit repeated_items_pack
  · obtain ⟨bins, hlen, h⟩ := exists_packing_optBins repeated_items_fit
    rw [← hlen]
    obtain ⟨hperm, hcap⟩ := isPacking_iff.mp h
    match bins with
    | [] => simp at hperm
    | [b] =>
      have hsum := hperm.sum_eq
      have hb := hcap b (by simp)
      simp at hsum
      omega
    | _ :: _ :: _ => simp

-- The volume is 7/5, strictly between 1 and 2, independently of the packing theorem.
example : ⌈(([2, 2, 3] : List ℕ).sum : ℝ) / 5⌉₊ = 2 := by
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    norm_num
  · have h : 1 < ⌈(([2, 2, 3] : List ℕ).sum : ℝ) / 5⌉₊ := Nat.lt_ceil.mpr (by norm_num)
    exact h

example : ⌈(7 : ℝ) / 5⌉₊ ≤ 2 := by
  simpa using ceil_volume_le repeated_items_pack (by decide)

example : JointlyOverfull 5 [2, 2] [3] := jointlyOverfull_iff_not_fit.mpr (by decide)

example : ¬ JointlyOverfull 5 [2] [3] := by
  intro h
  exact jointlyOverfull_iff_not_fit.mp h (by decide)

example (hfit : ∀ a ∈ ([] : List ℕ), a ≤ 0) : optBins [] 0 hfit = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact optBins_le hfit (bins := []) (isPacking_iff.mpr (by simp))

-- Two zero-sized items still need a bin, even though their total load is zero.
example (hfit : ∀ a ∈ ([0, 0] : List ℕ), a ≤ 0) : optBins [0, 0] 0 hfit = 1 := by
  apply le_antisymm
  · apply optBins_le hfit (bins := [[0, 0]])
    exact isPacking_iff.mpr (by simp)
  · obtain ⟨bins, hlen, h⟩ := exists_packing_optBins hfit
    rw [← hlen]
    cases bins with
    | nil => simpa using (isPacking_iff.mp h).1.length_eq
    | cons b bins => simp

end Cslib.Algorithms.Lean.Online.BinPacking
