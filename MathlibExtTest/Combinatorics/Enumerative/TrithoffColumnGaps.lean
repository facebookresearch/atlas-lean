/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.TrithoffColumnGaps
import MathlibExt.Combinatorics.Enumerative.TrithoffRowNumber

/-!
# Two consecutive gaps in the Trithoff first column

The second occurrences of $a$ and $b$ have one-based positions three and six. Their sum
predicts a gap of three from row nine to row ten. The preceding gap, from row eight to
row nine, is only two. Compute the initial two entries here from their numerals and
use the gap criterion for the third entry.
-/

namespace MathlibExtTest.TrithoffColumnGaps

open MetaMathlibExt InfiniteWord

private noncomputable abbrev entry (i : ℕ) := Nat.nth (fun m => 0 < m ∧ ∃ w,
  IsTribonacciRepr w m ∧ w.getD 0 0 = 1) i

example : entry 7 = 16 ∧ entry 8 = 18 ∧ entry 9 = 21 := by
  have r₈ : IsTribonacciRepr [1, 1, 0, 0, 1] 16 := ⟨by simp, by decide, by decide⟩
  have r₉ : IsTribonacciRepr [1, 0, 1, 0, 1] 18 := ⟨by simp, by decide, by decide⟩
  have e₈ : entry 7 = 16 := (trithoff_row_number_eq _ _ r₈).1
  have e₉ : entry 8 = 18 := (trithoff_row_number_eq _ _ r₉).1
  let A (n : ℕ) := tribonacciWord n = .a
  let B (n : ℕ) := tribonacciWord n = .b
  have ha : Nat.nth A 1 = 2 := by
    have h : A 2 := by decide
    simpa only [show Nat.count A 2 = 1 by decide] using Nat.nth_count h
  have hb : Nat.nth B 1 = 5 := by
    have h : B 5 := by decide
    simpa only [show Nat.count B 5 = 1 by decide] using Nat.nth_count h
  have gap : entry 9 = entry 8 + 3 := (trithoff_first_column_sub 8).2.mpr
    ⟨1, by change 9 = (Nat.nth A 1 + 1) + (Nat.nth B 1 + 1); rw [ha, hb]⟩
  exact ⟨e₈, e₉, by omega⟩

end MathlibExtTest.TrithoffColumnGaps
