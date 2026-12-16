/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.List.WordTiling
import Mathlib.Data.List.TakeDrop

/-!
# Recovering the original offsets of contiguous block occurrences

A block label denotes a position in the tiling, not the first occurrence of that word
in the concatenation. Its start is the total length of all earlier blocks. Reading the
corresponding half-open interval returns that exact block. Distinct earlier/later blocks
are disjoint, and successive intervals meet without gaps.
-/

@[expose] public section
namespace List.WordTiling
variable {α : Type*}

/-- **Start offset of block `i`, measured in symbols of the flattened word.** `offset Q i` is the
total length of the first `i` blocks of `Q`, which is the whole flattened length when
`i ≥ Q.length`.

Source: defined here (cumulative block lengths for a contiguous partition). -/
def offset (Q : List (List α)) (i : ℕ) := (Q.take i).flatten.length

/-- **Adjacent block boundaries differ by the length of that occurrence.**

Source: derived here (prefix lengths of the list of blocks). -/
theorem offset_succ (Q : List (List α)) (i : ℕ) (h : i < Q.length) :
    offset Q (i+1) = offset Q i + Q[i].length := by
  induction Q generalizing i with
  | nil => simp at h
  | cons b bs ih => cases i with
    | zero => simp [offset]
    | succ i => simpa [offset,Nat.add_assoc] using congrArg (b.length + ·) (ih i (by simpa using h))

/-- **Offsets increase monotonically, even when some competing block lengths vanish.**

Source: derived here (nesting of list prefixes and their flattened lengths). -/
theorem offset_mono (Q : List (List α)) {i j : ℕ} (h : i ≤ j) : offset Q i ≤ offset Q j := by
  induction Q generalizing i j with
  | nil => simp [offset]
  | cons b bs ih => cases i with
    | zero => simp [offset]
    | succ i => cases j with
      | zero => omega
      | succ j => simpa [offset] using Nat.add_le_add_left (ih (Nat.le_of_succ_le_succ h)) b.length

/-- **Recover the exact block from its original text interval.** This reads by the
starting position and length, so it remains correct for repeated equal block words.

Source: derived here (direct cut replay on the flattened list). -/
theorem slice (Q : List (List α)) (i : ℕ) (h : i < Q.length) :
    (Q.flatten.drop (offset Q i)).take Q[i].length = Q[i] := by
  induction Q generalizing i with
  | nil => simp at h
  | cons b bs ih => cases i with
    | zero => simp [offset]
    | succ i =>
      have hi : i < bs.length := by simpa using h
      change ((b++bs.flatten).drop (b++(bs.take i).flatten).length).take bs[i].length = bs[i]
      rw [List.length_append,List.drop_append,List.drop_eq_nil_of_le (Nat.le_add_right ..)]
      simpa [offset] using ih i (by simpa using h)

/-- **The interval of a genuine occurrence stays within the original word.**

Source: derived here (the succeeding boundary and monotonicity of cumulative lengths). -/
theorem endpoint_le (Q : List (List α)) (i : ℕ) (h : i < Q.length) :
    offset Q i + Q[i].length ≤ Q.flatten.length := by
  rw [← offset_succ _ _ h]; simpa [offset] using (offset_mono Q (i := i+1) (j := Q.length) h)

end List.WordTiling
