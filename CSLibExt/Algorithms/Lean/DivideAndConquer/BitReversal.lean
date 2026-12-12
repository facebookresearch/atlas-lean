/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.OfList

/-!
# Recursive bit reversal of a word

A split separates the letters in positions $1,3,5,\ldots$ from those in positions
$2,4,6,\ldots$. Bit reversal recursively reorders each subsequence, then appends the two
results. The proof of involution turns this rule around: on two consecutive blocks of the
same power-of-two length, bit reversal interleaves the reordered blocks.
-/

@[expose] public section

namespace List

open Cslib.Algorithms.Lean.BraunTree

variable {α : Type*}

private theorem parityLengths (w : List α) :
    (take_nths 0 1 w).length = (w.length + 1) / 2 ∧
    (take_nths 1 1 w).length = w.length / 2 := by
  have h := congrArg List.length (take_nths_01_interleave w)
  rw [length_interleave] at h
  have := length_take_nths w
  omega

/-- **Bit reversal of a word.** A word of length at most one is unchanged. For a longer word,
recursively reorder the letters in odd-numbered positions and the letters in even-numbered
positions, then concatenate those results in that order. Positions are counted from one.

Source: Jeff Erickson,
[*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
Spring 2018, Lecture 1, “Strings”, Exercise 19, p. 13 (PDF p. 18), defines this recurrence for words
over a finite alphabet; the definition here allows letters of any type. -/
def bitReverse (w : List α) : List α :=
  if w.length ≤ 1 then w
  else (take_nths 0 1 w).bitReverse ++ (take_nths 1 1 w).bitReverse
termination_by w.length
decreasing_by all_goals have := parityLengths w; omega

/-- **Bit reversal preserves word length.** For every finite word $w$ over any alphabet,
bit reversal produces a word with exactly as many letters as $w$.

Source: Jeff Erickson,
[*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
Spring 2018, Lecture 1, “Strings”, Exercise 19(a), p. 13 (PDF p. 18), poses length preservation as
an exercise, for words over a finite alphabet; the extension to any alphabet is proved here. -/
@[simp] theorem length_bitReverse (w : List α) : w.bitReverse.length = w.length := by
  induction w using bitReverse.induct with
  | case1 w h => rw [bitReverse, ite_eq_left h]
  | case2 w h ih₁ ih₂ =>
    rw [bitReverse, ite_eq_right h, length_append, ih₁, ih₂]
    have := parityLengths w
    omega

private theorem bitReverse_interleave {u v : List α} (huv : u.length = v.length)
    (hu : 0 < u.length) :
    (u.interleave v).bitReverse = u.bitReverse ++ v.bitReverse := by
  have h := take_nths_01_interleave' (Or.inl huv)
  rw [bitReverse, ite_eq_right (by rw [length_interleave]; omega), h.1, h.2]

private theorem halves_length {w : List α} {n : ℕ} (hw : w.length = 2 ^ (n + 1)) :
    (take_nths 0 1 w).length = 2 ^ n ∧ (take_nths 1 1 w).length = 2 ^ n := by
  have h := parityLengths w
  rw [hw, Nat.pow_succ] at h
  omega

-- The two concatenated blocks become alternating subsequences. At the inductive step,
-- first interleave their odd subsequences, then their even subsequences.
private theorem bitReverse_append {u v : List α} {n : ℕ}
    (hu : u.length = 2 ^ n) (hv : v.length = 2 ^ n) :
    (u ++ v).bitReverse = u.bitReverse.interleave v.bitReverse := by
  induction n generalizing u v with
  | zero =>
    obtain ⟨a, rfl⟩ := length_eq_one_iff.mp (hu.trans (Nat.pow_zero _))
    obtain ⟨b, rfl⟩ := length_eq_one_iff.mp (hv.trans (Nat.pow_zero _))
    simp [bitReverse, take_nths]
  | succ n ih =>
    let a := take_nths 0 1 u
    let b := take_nths 1 1 u
    let c := take_nths 0 1 v
    let d := take_nths 1 1 v
    obtain ⟨ha : a.length = 2 ^ n, hb : b.length = 2 ^ n⟩ := halves_length hu
    obtain ⟨hc : c.length = 2 ^ n, hd : d.length = 2 ^ n⟩ := halves_length hv
    have hab : a.interleave b = u := take_nths_01_interleave u
    have hcd : c.interleave d = v := take_nths_01_interleave v
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    calc
      (u ++ v).bitReverse = ((a ++ c).interleave (b ++ d)).bitReverse := by
        rw [interleave_append_append_of_length_eq_length (ha.trans hb.symm), hab, hcd]
      _ = (a ++ c).bitReverse ++ (b ++ d).bitReverse :=
        bitReverse_interleave (by simp [ha, hb, hc, hd]) (by rw [length_append, ha, hc]; omega)
      _ = (a.bitReverse ++ b.bitReverse).interleave (c.bitReverse ++ d.bitReverse) := by
        rw [ih ha hc, ih hb hd, interleave_append_append_of_length_eq_length
          (by simpa only [length_bitReverse] using ha.trans hc.symm)]
      _ = u.bitReverse.interleave v.bitReverse := by
        rw [← bitReverse_interleave (ha.trans hb.symm) (ha.symm ▸ hpos), hab,
          ← bitReverse_interleave (hc.trans hd.symm) (hc.symm ▸ hpos), hcd]

/-- **Bit reversal is an involution on words of power-of-two length.** If a word has $2^n$
letters for a natural number $n$, applying bit reversal twice returns the original word.

Source: Jeff Erickson,
[*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
Spring 2018, Lecture 1, “Strings”, Exercise 19(b), p. 13 (PDF p. 18), poses this identity as an
exercise, at power-of-two lengths over a finite alphabet; the extension to any alphabet is proved
here. -/
theorem bitReverse_bitReverse {w : List α} {n : ℕ} (hw : w.length = 2 ^ n) :
    w.bitReverse.bitReverse = w := by
  induction n generalizing w with
  | zero =>
    obtain ⟨a, rfl⟩ := length_eq_one_iff.mp (hw.trans (Nat.pow_zero _))
    simp [bitReverse]
  | succ n ih =>
    obtain ⟨ha, hb⟩ := halves_length hw
    have h : ¬w.length ≤ 1 := by
      rw [hw, Nat.pow_succ]
      have := Nat.two_pow_pos n
      omega
    rw [bitReverse.eq_def w, ite_eq_right h,
      bitReverse_append (by simpa using ha) (by simpa using hb), ih ha, ih hb,
      take_nths_01_interleave]

end List
