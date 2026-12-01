/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Stream.Init
import Mathlib.Tactic.IntervalCases
import MathlibExt.Combinatorics.InfiniteWord.FibonacciWordPrefix
import MathlibExt.Combinatorics.Words.BalancedPrefixPositions

/-! # Tests for relative positions in the Fibonacci word with a balanced prefix -/

namespace MetaMathlibExt

-- With prefix `ba`, the start is `baabaab…`. At rank three the positions are 4 and 6.
example : relativePosition ([false, true] ++ₛ (fun i => !fibInf i)) 3 = (3 : ℤ) - 1 := by
  let w : ℕ → Bool := [false, true] ++ₛ (fun i => !fibInf i)
  let sample (i : ℕ) := ([false, true, true, false, true, true, false] : List Bool).getD i false
  have atIndex (i : ℕ) (hi : i < 7) : w i = sample i := by
    have fib (j : ℕ) (hj : j < 5) : fibInf j =
        ([false, true, false, false, true, false, true, false] : List Bool).getD j false := by
      rw [← fibWord_four]
      exact (fibInf_agrees 4 j (by rw [fibWord_four]; simp; omega)).symm
    interval_cases i <;> simp [w, sample, Stream'.appendStream', Stream'.cons, fib]
  have count_sample (α : Bool) (m : ℕ) (hm : m ≤ 7) :
      Nat.count (fun i => w i = α) m = Nat.count (fun i => sample i = α) m :=
    le_antisymm
      (Nat.count_mono_left fun i hi h => (atIndex i (hi.trans_le hm)).symm.trans h)
      (Nat.count_mono_left fun i hi h => (atIndex i (hi.trans_le hm)).trans h)
  have ha : w 4 = true := (atIndex 4 (by decide)).trans (by decide)
  have hb : w 6 = false := (atIndex 6 (by decide)).trans (by decide)
  have hca : Nat.count (fun i => w i = true) 4 = 2 :=
    (count_sample true 4 (by decide)).trans (by decide)
  have hcb : Nat.count (fun i => w i = false) 6 = 2 :=
    (count_sample false 6 (by decide)).trans (by decide)
  calc
    relativePosition w (2 + 1) = (6 : ℤ) - 4 := relativePosition_succ_eq_sub_of_count ha hb hca hcb
    _ = (3 : ℤ) - 1 := by decide

-- At the last pair of `abab`, the second a and b are at positions 2 and 3.
example : relativePosition ([true, false, true, false] ++ₛ (fun i => !fibInf i)) 2 = 1 := by
  let w : ℕ → Bool := [true, false, true, false] ++ₛ (fun i => !fibInf i)
  have hca : Nat.count (fun i => w i = true) 2 = 1 := by decide
  have hcb : Nat.count (fun i => w i = false) 3 = 1 := by decide
  calc
    relativePosition w (1 + 1) = (3 : ℤ) - 2 :=
      relativePosition_succ_eq_sub_of_count (by rfl) (by rfl) hca hcb
    _ = 1 := by decide

-- A client can use both clauses at consecutive ranks on the prefix boundary.
example (h : IsEquilibriousWord [0, 1, 0, 1]) :
    relativePosition ([true, false, true, false] ++ₛ (fun i => !fibInf i)) 2 = 1 ∧
      relativePosition ([true, false, true, false] ++ₛ (fun i => !fibInf i)) 3 = 1 := by
  have p := relativePosition_prepend_equilibrious_fibonacci [true, false, true, false]
    (j := 2) rfl h
  exact ⟨p.2 rfl 2 (by decide) (by decide), p.1 3 (by decide)⟩

end MetaMathlibExt
