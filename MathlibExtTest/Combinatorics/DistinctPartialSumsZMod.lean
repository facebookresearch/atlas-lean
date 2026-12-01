/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Dedup
import MathlibExt.Combinatorics.DistinctPartialSumsZMod

open MathlibExt.Combinatorics.ValidOrderingWanted

-- At size three, keeping the opposite pair 2, 3 last would repeat the first partial sum.
example : ¬ (([1, 2, 3] : List (ZMod 5)).scanl (· + ·) 0).tail.Nodup := by
  simp only [List.scanl_cons, List.scanl_nil, List.tail_cons]
  decide

example : ∃ l : List (ZMod 5), l.Perm ({1, 2, 3} : Finset (ZMod 5)).toList ∧
    (l.scanl (· + ·) 0).tail = [2, 3, 1] ∧ (l.scanl (· + ·) 0).tail.Nodup := by
  have hs : (([2, 1, 3] : List (ZMod 5)).scanl (· + ·) 0).tail = [2, 3, 1] := by
    simp only [List.scanl_cons, List.scanl_nil, List.tail_cons]
    decide
  refine ⟨[2, 1, 3], ?_, hs, hs ▸ (by decide : ([2, 3, 1] : List (ZMod 5)).Nodup)⟩
  exact List.perm_of_nodup_nodup_toFinset_eq (by decide) (Finset.nodup_toList _)
    (by simp; decide)

-- A four-element example wraps modulo 65537 and sums to zero. The terminal zero is allowed:
-- adding the empty partial sum would spoil this ordering.
example : ∃ l : List (ZMod 65537),
    l.Perm ({65536, 3, 1, 65534} : Finset (ZMod 65537)).toList ∧
    (l.scanl (· + ·) 0).tail = [65536, 2, 3, 0] ∧ (l.scanl (· + ·) 0).tail.Nodup ∧
    ¬ (l.scanl (· + ·) 0).Nodup := by
  have hs : ([65536, 3, 1, 65534] : List (ZMod 65537)).scanl (· + ·) 0 =
      [0, 65536, 2, 3, 0] := by
    simp only [List.scanl_cons, List.scanl_nil]
    decide
  refine ⟨[65536, 3, 1, 65534], ?_, ?_⟩
  · exact List.perm_of_nodup_nodup_toFinset_eq (by decide) (Finset.nodup_toList _) (by simp)
  · rw [hs]
    decide

-- A concrete client using both conclusions of the public theorem.
example : ∃ l : List (ZMod 3), l.Perm ({1, 2} : Finset (ZMod 3)).toList ∧
    (l.scanl (· + ·) 0).tail.toFinset.card = 2 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hlog : (1 : ℝ) < Real.log 3 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three
  have hupper : Real.log 3 ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    norm_num at h
    exact h
  have hsize : (2 : ℝ) ≤ Real.log 3 / Real.log (Real.log 3) := by
    apply (le_div_iff₀ (Real.log_pos hlog)).mpr
    linarith [Real.log_le_sub_one_of_pos (show 0 < Real.log 3 by linarith)]
  have hcard : ({1, 2} : Finset (ZMod 3)).card = 2 := by decide
  obtain ⟨l, hl, hn⟩ := exists_distinct_partial_sums_ordering_zmod 3 {1, 2} (by decide)
    (by simpa only [hcard, Nat.cast_ofNat] using hsize)
  refine ⟨l, hl, ?_⟩
  rw [List.toFinset_card_of_nodup hn, List.length_tail, List.length_scanl, hl.length_eq,
    Finset.length_toList, Nat.add_sub_cancel, hcard]
