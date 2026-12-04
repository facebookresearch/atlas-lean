/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Dist
public import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.WLOG

/-!
# Edit distance between finite words

The edit distance `ed(x, y)` of two finite words is the least number of insertions, deletions
and substitutions of single letters that turn `x` into `y`. This file defines it through chains
of one-step edits and proves the elementary facts that Ganguly, Mossel and Rácz use for words
with overlap in their analysis of sequence assembly from corrupted shotgun reads.

## Main definitions

* `OneEdit x y`: `y` arises from `x` by one insertion, deletion or substitution of a letter.
* `EditsIn k x y`: a chain of exactly `k` one-step edits leads from `x` to `y`.
* `editDist x y`: `sInf {k | EditsIn k x y}`.
* `window x i m`: the list `(x.drop i).take m` of the letters of `x` at the `0`-based positions
  `i, …, i + m - 1`.

## Main results

* `editDist_le` and `editsIn_editDist`: `editDist x y` is the least length of a chain.
* `editDist_comm`, `editDist_triangle` and `editDist_eq_zero_iff`: the metric axioms.
* `length_le_length_add_editDist`, `editDist_le_length_add_length`, `editDist_nil_right` and
  `editDist_nil_left`: length bounds, and `ed(x, []) = |x|`.
* `editDist_append_le`: subadditivity under concatenation.
* `editDist_dropLast_le` and `editDist_le_append_singleton`: deleting the last letter of both
  words does not increase the edit distance (inequality (3) of the source).
* `editDist_take_le`: the same for prefixes of one length of two words of equal length.
* `length_window` and `editDist_window_le`: two windows of length `m` of one word starting at
  `i` and `j` are at edit distance at most `2 |i - j|`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 2 (the edit distance `ed`), Section 4.3 (inequality (3)) and
Appendix A (proofs of Lemmas 4.1 and 4.3).
-/

@[expose] public section

namespace MetaMathlibExt.EditDistance

variable {α : Type*}

/-- **One edit operation on a word.** `OneEdit x y` holds when there are words `u`, `v` and
letters `a`, `b` with `x = u ++ v` and `y = u ++ a :: v` (insertion of `a`), or
`x = u ++ a :: v` and `y = u ++ v` (deletion of `a`), or `x = u ++ a :: v` and
`y = u ++ b :: v` (substitution of `b` for `a`; `b = a` is allowed).

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 2 (the deletion, insertion and substitution operations that
define the edit distance `ed`). -/
def OneEdit (x y : List α) : Prop :=
  ∃ (u v : List α) (a b : α),
    (x = u ++ v ∧ y = u ++ a :: v) ∨ (x = u ++ a :: v ∧ y = u ++ v) ∨
      (x = u ++ a :: v ∧ y = u ++ b :: v)

/-- **Chains of exactly `k` edit operations.** `EditsIn 0 x y` is `x = y`, and
`EditsIn (k + 1) x y` holds when some word `z` has `OneEdit x z` and `EditsIn k z y`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 2 (sequences of deletion, insertion or substitution operations
going from `x` to `y`). -/
def EditsIn : ℕ → List α → List α → Prop
  | 0, x, y => x = y
  | k + 1, x, y => ∃ z, OneEdit x z ∧ EditsIn k z y

/-- **Edit distance.** `editDist x y = sInf {k | EditsIn k x y}`, the infimum of the numbers of
single-letter insertions, deletions and substitutions of the chains going from `x` to `y`
(`sInf ∅ = 0` in `ℕ`).

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 2, the edit distance `ed (x, y)`. -/
noncomputable def editDist (x y : List α) : ℕ :=
  sInf {k | EditsIn k x y}

/-- **Window of a word.** `window x i m = (x.drop i).take m`: the letters of `x` at the
`0`-based positions `i, i + 1, …, i + m - 1`, the factor `x[i + 1, i + m]` in the `1`-based
notation of the source (`List.drop` and `List.take` stop at the end of `x`).

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 2, the substring notation `x[i, j]`. -/
def window (x : List α) (i m : ℕ) : List α :=
  (x.drop i).take m

private theorem oneEdit_symm {x y : List α} (h : OneEdit x y) : OneEdit y x := by
  obtain ⟨u, v, a, b, h | h | h⟩ := h
  · exact ⟨u, v, a, b, Or.inr (Or.inl ⟨h.2, h.1⟩)⟩
  · exact ⟨u, v, a, b, Or.inl ⟨h.2, h.1⟩⟩
  · exact ⟨u, v, b, a, Or.inr (Or.inr ⟨h.2, h.1⟩)⟩

private theorem oneEdit_append_right {x y : List α} (w : List α) (h : OneEdit x y) :
    OneEdit (x ++ w) (y ++ w) := by
  obtain ⟨u, v, a, b, h | h | h⟩ := h <;> obtain ⟨rfl, rfl⟩ := h
  · exact ⟨u, v ++ w, a, b, Or.inl ⟨by simp, by simp⟩⟩
  · exact ⟨u, v ++ w, a, b, Or.inr (Or.inl ⟨by simp, by simp⟩)⟩
  · exact ⟨u, v ++ w, a, b, Or.inr (Or.inr ⟨by simp, by simp⟩)⟩

private theorem oneEdit_append_left {x y : List α} (w : List α) (h : OneEdit x y) :
    OneEdit (w ++ x) (w ++ y) := by
  obtain ⟨u, v, a, b, h | h | h⟩ := h <;> obtain ⟨rfl, rfl⟩ := h
  · exact ⟨w ++ u, v, a, b, Or.inl ⟨by simp, by simp⟩⟩
  · exact ⟨w ++ u, v, a, b, Or.inr (Or.inl ⟨by simp, by simp⟩)⟩
  · exact ⟨w ++ u, v, a, b, Or.inr (Or.inr ⟨by simp, by simp⟩)⟩

private theorem oneEdit_length_le {x y : List α} (h : OneEdit x y) :
    y.length ≤ x.length + 1 := by
  obtain ⟨u, v, a, b, h | h | h⟩ := h <;> obtain ⟨rfl, rfl⟩ := h <;>
    simp only [List.length_append, List.length_cons] <;> omega

private theorem oneEdit_dropLast {x y : List α} (h : OneEdit x y) :
    x.dropLast = y.dropLast ∨ OneEdit x.dropLast y.dropLast := by
  obtain ⟨u, v, a, b, h | h | h⟩ := h <;> obtain ⟨rfl, rfl⟩ := h
  · rcases v.eq_nil_or_concat with rfl | ⟨v', c, rfl⟩
    · rcases u.eq_nil_or_concat with rfl | ⟨u', c, rfl⟩
      · left; simp
      · right; exact ⟨u', [], c, c, Or.inl ⟨by simp, by simp⟩⟩
    · right
      refine ⟨u, v', a, a, Or.inl ⟨by simp, ?_⟩⟩
      rw [show u ++ a :: v'.concat c = u ++ a :: v' ++ [c] by simp, List.dropLast_concat]
  · rcases v.eq_nil_or_concat with rfl | ⟨v', c, rfl⟩
    · rcases u.eq_nil_or_concat with rfl | ⟨u', c, rfl⟩
      · left; simp
      · right; exact ⟨u', [], c, c, Or.inr (Or.inl ⟨by simp, by simp⟩)⟩
    · right
      refine ⟨u, v', a, a, Or.inr (Or.inl ⟨?_, by simp⟩)⟩
      rw [show u ++ a :: v'.concat c = u ++ a :: v' ++ [c] by simp, List.dropLast_concat]
  · rcases v.eq_nil_or_concat with rfl | ⟨v', c, rfl⟩
    · left; simp
    · right
      refine ⟨u, v', a, b, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
      · rw [show u ++ a :: v'.concat c = u ++ a :: v' ++ [c] by simp, List.dropLast_concat]
      · rw [show u ++ b :: v'.concat c = u ++ b :: v' ++ [c] by simp, List.dropLast_concat]

private theorem editsIn_one {x y : List α} (h : OneEdit x y) : EditsIn 1 x y :=
  ⟨y, h, rfl⟩

private theorem EditsIn.trans {j k : ℕ} {x y z : List α} (h₁ : EditsIn j x y)
    (h₂ : EditsIn k y z) : EditsIn (j + k) x z := by
  induction j generalizing x with
  | zero =>
    have h : x = y := h₁
    subst h
    simpa using h₂
  | succ j ih =>
    obtain ⟨w, hw, h⟩ := h₁
    rw [show j + 1 + k = j + k + 1 by omega]
    exact ⟨w, hw, ih h⟩

private theorem EditsIn.symm {k : ℕ} {x y : List α} (h : EditsIn k x y) : EditsIn k y x := by
  induction k generalizing x y with
  | zero =>
    have h' : x = y := h
    exact h'.symm
  | succ k ih =>
    obtain ⟨z, hz, h⟩ := h
    exact (ih h).trans (editsIn_one (oneEdit_symm hz))

private theorem EditsIn.append_right {k : ℕ} {x y : List α} (w : List α)
    (h : EditsIn k x y) : EditsIn k (x ++ w) (y ++ w) := by
  induction k generalizing x with
  | zero =>
    have h' : x = y := h
    subst h'
    exact (rfl : x ++ w = x ++ w)
  | succ k ih =>
    obtain ⟨z, hz, h⟩ := h
    exact ⟨z ++ w, oneEdit_append_right w hz, ih h⟩

private theorem EditsIn.append_left {k : ℕ} {x y : List α} (w : List α)
    (h : EditsIn k x y) : EditsIn k (w ++ x) (w ++ y) := by
  induction k generalizing x with
  | zero =>
    have h' : x = y := h
    subst h'
    exact (rfl : w ++ x = w ++ x)
  | succ k ih =>
    obtain ⟨z, hz, h⟩ := h
    exact ⟨w ++ z, oneEdit_append_left w hz, ih h⟩

private theorem EditsIn.length_le {k : ℕ} {x y : List α} (h : EditsIn k x y) :
    y.length ≤ x.length + k := by
  induction k generalizing x with
  | zero =>
    have h' : x = y := h
    subst h'
    simp
  | succ k ih =>
    obtain ⟨z, hz, h⟩ := h
    have h1 := oneEdit_length_le hz
    have h2 := ih h
    omega

private theorem EditsIn.dropLast {k : ℕ} {x y : List α} (h : EditsIn k x y) :
    ∃ j ≤ k, EditsIn j x.dropLast y.dropLast := by
  induction k generalizing x with
  | zero =>
    have h' : x = y := h
    subst h'
    exact ⟨0, le_rfl, (rfl : x.dropLast = x.dropLast)⟩
  | succ k ih =>
    obtain ⟨z, hz, h⟩ := h
    obtain ⟨j, hj, h⟩ := ih h
    rcases oneEdit_dropLast hz with he | he
    · exact ⟨j, by omega, by rw [he]; exact h⟩
    · exact ⟨j + 1, by omega, ⟨z.dropLast, he, h⟩⟩

private theorem editsIn_length_nil (x : List α) : EditsIn x.length x [] := by
  induction x with
  | nil => exact (rfl : ([] : List α) = [])
  | cons a x ih => exact ⟨x, ⟨[], x, a, a, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, ih⟩

private theorem editsIn_length_add_length (x y : List α) :
    EditsIn (x.length + y.length) x y :=
  (editsIn_length_nil x).trans (editsIn_length_nil y).symm

/-- **A chain of edits bounds the edit distance.** For words `x`, `y` and a natural number
`k`, if a chain of exactly `k` one-step edits leads from `x` to `y`, then
`editDist x y ≤ k`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 2 (`ed (x, y)` is the minimum number of operations going from
`x` to `y`). -/
theorem editDist_le {k : ℕ} {x y : List α} (h : EditsIn k x y) : editDist x y ≤ k :=
  Nat.sInf_le h

/-- **The edit distance is attained by a chain.** For all words `x` and `y`, some chain of
exactly `editDist x y` one-step edits leads from `x` to `y`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 2 (`ed (x, y)` is the minimum number of operations going from
`x` to `y`). -/
theorem editsIn_editDist (x y : List α) : EditsIn (editDist x y) x y :=
  Nat.sInf_mem (s := {k | EditsIn k x y}) ⟨_, editsIn_length_add_length x y⟩

/-- **Symmetry of the edit distance.** For all words `x` and `y`,
`editDist x y = editDist y x`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 2 (definition of `ed`) and Section 4.3 (`ed` used as a
distance in the proofs of Lemmas 4.5 and 4.6). -/
theorem editDist_comm (x y : List α) : editDist x y = editDist y x :=
  le_antisymm (editDist_le (editsIn_editDist y x).symm) (editDist_le (editsIn_editDist x y).symm)

/-- **Triangle inequality for the edit distance.** For all words `x`, `y` and `z`,
`editDist x z ≤ editDist x y + editDist y z`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 4.3, the triangle inequality in the proofs of Lemmas 4.5
and 4.6. -/
theorem editDist_triangle (x y z : List α) : editDist x z ≤ editDist x y + editDist y z :=
  editDist_le ((editsIn_editDist x y).trans (editsIn_editDist y z))

/-- **A word is at edit distance zero from itself.** For every word `x`, `editDist x x = 0`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 2 (with `ε = 0` approximate reconstruction is exact
reconstruction). -/
theorem editDist_self (x : List α) : editDist x x = 0 :=
  Nat.eq_zero_of_le_zero (editDist_le (rfl : x = x))

/-- **Zero edit distance means equal words.** For all words `x` and `y`,
`editDist x y = 0` if and only if `x = y`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 2 (with `ε = 0` approximate reconstruction is exact
reconstruction). -/
theorem editDist_eq_zero_iff {x y : List α} : editDist x y = 0 ↔ x = y := by
  constructor
  · intro h
    have h' := editsIn_editDist x y
    rw [h] at h'
    exact h'
  · rintro rfl
    exact editDist_self x

/-- **Lengths differ by at most the edit distance.** For all words `x` and `y`,
`y.length ≤ x.length + editDist x y`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 2 (the remark `ed (X, ∅) = n`) and Appendix A (proof of
Lemma 4.1: on words of equal length, deletions and insertions are equally many). -/
theorem length_le_length_add_editDist (x y : List α) : y.length ≤ x.length + editDist x y :=
  (editsIn_editDist x y).length_le

/-- **The edit distance is at most the total length.** For all words `x` and `y`,
`editDist x y ≤ x.length + y.length`: delete every letter of `x`, then insert every letter of
`y`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Appendix A (proof of Lemma 4.3: going from one word to another by
deletions followed by insertions). -/
theorem editDist_le_length_add_length (x y : List α) :
    editDist x y ≤ x.length + y.length :=
  editDist_le (editsIn_length_add_length x y)

/-- **Edit distance to the empty word.** For every word `x`, `editDist x [] = x.length`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 2, the remark `ed (X, ∅) = n` after (2). -/
theorem editDist_nil_right (x : List α) : editDist x [] = x.length := by
  refine le_antisymm (by simpa using editDist_le_length_add_length x []) ?_
  have h := length_le_length_add_editDist [] x
  rw [editDist_comm] at h
  simpa using h

/-- **Edit distance from the empty word.** For every word `y`, `editDist [] y = y.length`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 2, the remark `ed (X, ∅) = n` after (2). -/
theorem editDist_nil_left (y : List α) : editDist [] y = y.length := by
  rw [editDist_comm, editDist_nil_right]

/-- **Subadditivity of the edit distance.** For all words `x₁`, `x₂`, `y₁` and `y₂`,
`editDist (x₁ ++ x₂) (y₁ ++ y₂) ≤ editDist x₁ y₁ + editDist x₂ y₂`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Appendix A (the first display of the proof of Lemma 4.1) and
Section 4.3 (subadditivity in the proof of Lemma 4.6). -/
theorem editDist_append_le (x₁ x₂ y₁ y₂ : List α) :
    editDist (x₁ ++ x₂) (y₁ ++ y₂) ≤ editDist x₁ y₁ + editDist x₂ y₂ :=
  editDist_le (((editsIn_editDist x₁ y₁).append_right x₂).trans
    ((editsIn_editDist x₂ y₂).append_left y₁))

/-- **Deleting the last letters does not increase the edit distance.** For all words `x` and
`y`, `editDist x.dropLast y.dropLast ≤ editDist x y`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 4.3, inequality (3). -/
theorem editDist_dropLast_le (x y : List α) :
    editDist x.dropLast y.dropLast ≤ editDist x y := by
  obtain ⟨j, hj, h⟩ := (editsIn_editDist x y).dropLast
  exact (editDist_le h).trans hj

/-- **Appending a letter to both words does not decrease the edit distance.** For all words
`x`, `y` and letters `a`, `b`, `editDist x y ≤ editDist (x ++ [a]) (y ++ [b])`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 4.3, inequality (3). -/
theorem editDist_le_append_singleton (x y : List α) (a b : α) :
    editDist x y ≤ editDist (x ++ [a]) (y ++ [b]) := by
  simpa using editDist_dropLast_le (x ++ [a]) (y ++ [b])

/-- **Prefixes of one length are at most as far apart.** For words `x` and `y` of equal length
and every natural number `j`, `editDist (x.take j) (y.take j) ≤ editDist x y`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 4.3, inequality (3), and Appendix A (its use in the proof of
Lemma 4.2). -/
theorem editDist_take_le {x y : List α} (h : x.length = y.length) (j : ℕ) :
    editDist (x.take j) (y.take j) ≤ editDist x y := by
  induction hd : x.length - j generalizing x y with
  | zero =>
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
  | succ d ih =>
    have hx : x.dropLast.length = y.dropLast.length := by simp [h]
    have hd' : x.dropLast.length - j = d := by simp only [List.length_dropLast]; omega
    have key := ih hx hd'
    have ex : x.dropLast.take j = x.take j := by
      rw [List.dropLast_eq_take, List.take_take]
      congr 1
      omega
    have ey : y.dropLast.take j = y.take j := by
      rw [List.dropLast_eq_take, List.take_take]
      congr 1
      omega
    rw [ex, ey] at key
    exact key.trans (editDist_dropLast_le x y)

/-- **Length of a window.** For a word `x` and natural numbers `i`, `m` with
`i + m ≤ x.length`, the window `window x i m` has exactly `m` letters.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 2 (the reads `X [T_i, T_i + L - 1]` of length `L`). -/
theorem length_window {x : List α} {i m : ℕ} (h : i + m ≤ x.length) :
    (window x i m).length = m := by
  simp only [window, List.length_take, List.length_drop]
  omega

private theorem editDist_append_append_le (u w v : List α) :
    editDist (u ++ w) (w ++ v) ≤ u.length + v.length := by
  have h₁ : editDist w (w ++ v) ≤ v.length := by
    calc editDist w (w ++ v) = editDist (w ++ []) (w ++ v) := by simp
      _ ≤ editDist w w + editDist [] v := editDist_append_le _ _ _ _
      _ = v.length := by rw [editDist_self, editDist_nil_left, zero_add]
  calc editDist (u ++ w) (w ++ v) = editDist (u ++ w) ([] ++ (w ++ v)) := by simp
    _ ≤ editDist u [] + editDist w (w ++ v) := editDist_append_le _ _ _ _
    _ ≤ u.length + v.length := by rw [editDist_nil_right]; omega

private theorem editDist_take_drop_take_le (y : List α) (m k : ℕ) :
    editDist (y.take m) ((y.drop k).take m) ≤ 2 * k := by
  rcases le_or_gt k m with hkm | hkm
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkm
    have e₁ : y.take (k + r) = y.take k ++ (y.drop k).take r := List.take_add ..
    have e₂ : (y.drop k).take (k + r) =
        (y.drop k).take r ++ ((y.drop k).drop r).take k := by
      rw [Nat.add_comm, List.take_add]
    rw [e₁, e₂]
    calc _ ≤ (y.take k).length + (((y.drop k).drop r).take k).length :=
          editDist_append_append_le _ _ _
      _ ≤ 2 * k := by simp only [List.length_take]; omega
  · calc _ ≤ (y.take m).length + ((y.drop k).take m).length :=
          editDist_le_length_add_length _ _
      _ ≤ 2 * k := by simp only [List.length_take]; omega

/-- **Shifted windows are close in edit distance.** For every word `x` and natural numbers
`i`, `j`, `m`, the windows of length `m` of `x` starting at `i` and at `j` satisfy
`editDist (window x i m) (window x j m) ≤ 2 * Nat.dist i j`: delete the first `|i - j|` letters
of one and append the next `|i - j|` letters of `x`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Appendix A, proof of Lemma 4.3
(`ed (X [1, m], X [1 + k, m + k]) ≤ 2k`), and Corollary 4.4(a). -/
theorem editDist_window_le (x : List α) (i j m : ℕ) :
    editDist (window x i m) (window x j m) ≤ 2 * Nat.dist i j := by
  wlog hij : i ≤ j generalizing i j
  · rw [editDist_comm, Nat.dist_comm]
    exact this j i (by omega)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.dist_eq_sub_of_le hij, Nat.add_sub_cancel_left]
  have h := editDist_take_drop_take_le (x.drop i) m k
  rwa [List.drop_drop] at h

end MetaMathlibExt.EditDistance
