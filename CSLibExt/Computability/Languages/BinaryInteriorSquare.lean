/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.Finite
public import MathlibExt.Combinatorics.InfiniteWord.BinarySquareFreeWord

/-! # Binary words with a square strictly inside -/

@[expose] public section

namespace Cslib.Language

open MetaMathlibExt

/-- **Binary words with an interior square.** The two copies of a nonempty block must be
consecutive, with at least one letter before the first and after the second.

Source: Jeff Erickson, *Models of Computation*, Spring 2018 (December 28, 2018), Lecture 3,
Exercise 4(o), printed p. 23 (PDF p. 58),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
This is the binary language in the exercise. -/
def binaryInteriorSquare : Language Bool :=
  {w | ∃ x s y : List Bool, x ≠ [] ∧ IsWordSquare s ∧ y ≠ [] ∧ w = x ++ s ++ y}

private theorem mem_iff_interior_not_squareFree (w : List Bool) :
    w ∈ binaryInteriorSquare ↔ ¬ IsSquareFreeWord w.tail.dropLast := by
  constructor
  · rintro ⟨x, s, y, hx, hs, hy, rfl⟩ h
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hx
    apply h s _ hs
    change s <:+: (t ++ s ++ y).dropLast
    simpa only [List.dropLast_append_of_ne_nil hy] using List.infix_append t s y.dropLast
  · intro h
    have hne : w.tail.dropLast ≠ [] := by
      intro heq
      apply h
      rw [heq, isSquareFreeWord_iff_inits_tails]
      decide
    obtain ⟨s, hsw, hs⟩ : ∃ s, s <:+: w.tail.dropLast ∧ IsWordSquare s := by
      by_contra! hall
      exact h hall
    cases w with
    | nil => exact (hne rfl).elim
    | cons a t =>
      have ht : t ≠ [] := by rintro rfl; exact hne rfl
      obtain ⟨l, r, hlr⟩ := hsw
      change l ++ s ++ r = t.dropLast at hlr
      refine ⟨a :: l, s, r ++ [t.getLast ht], by simp, hs, by simp, ?_⟩
      change a :: t = a :: ((l ++ s) ++ (r ++ [t.getLast ht]))
      rw [← List.append_assoc, hlr, List.dropLast_concat_getLast]

/-- **Seven interiors describe all exceptions.** Remove one symbol at each end of a binary
word (leaving the empty list for lengths zero and one). The word belongs exactly when the
remaining list is not one of the seven square-free binary words: the empty word, the two single
letters, the two pairs of unequal letters and the two alternating triples.

Source: Jeff Erickson, *Models of Computation*, Spring 2018 (December 28, 2018), Lecture 3,
Exercise 4(o), printed p. 23 (PDF p. 58),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
This finite-exception description is derived for the exercise's language. -/
theorem mem_binaryInteriorSquare_iff (w : List Bool) :
    w ∈ binaryInteriorSquare ↔ w.tail.dropLast ∉
      [[], [false], [true], [false, true], [true, false], [false, true, false],
        [true, false, true]] := by
  rw [mem_iff_interior_not_squareFree, isSquareFreeWord_bool_iff]

/-- **Six is the sharp threshold for an interior square.** Every binary word of length at
least six has a square with a letter to spare on either side. Some word of length five does not.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 3, Exercise 4(o), p.
23 (PDF p. 58),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks whether binary words with a nonempty square and nonempty margins form a
regular language. It gives no length cutoff; the sharp threshold six is proved here. -/
theorem binaryInteriorSquare_sharp_threshold :
    (∀ w : List Bool, 6 ≤ w.length → w ∈ binaryInteriorSquare) ∧
      ∃ w : List Bool, w.length = 5 ∧ w ∉ binaryInteriorSquare := by
  constructor
  · intro w hw
    rw [mem_iff_interior_not_squareFree]
    intro h
    obtain ⟨e, he | he⟩ := exists_short_square_infix_bool (w := w.tail.dropLast)
      (by simp only [List.length_dropLast, List.length_tail]; omega)
    · exact h _ he ⟨[e], by simp, rfl⟩
    · exact h _ he ⟨[e, !e], by simp, rfl⟩
  · refine ⟨[true, true, false, true, true], rfl, ?_⟩
    rw [mem_binaryInteriorSquare_iff]
    decide

/-- **Strict interior square detection is regular on two letters.** A finite automaton can
decide whether a binary input has two consecutive copies of a nonempty block, neither
starting at the left endpoint nor finishing at the right endpoint of the input.

Source: Jeff Erickson, *Models of Computation*, Spring 2018 (December 28, 2018), Lecture 3,
Exercise 4(o), printed p. 23 (PDF p. 58),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
This answers the stated binary regularity problem. -/
theorem isRegular_binaryInteriorSquare : binaryInteriorSquare.IsRegular := by
  apply _root_.Language.IsRegular.of_compl
  apply IsRegular.of_length_le 5
  intro w hw
  by_contra! h
  exact hw (binaryInteriorSquare_sharp_threshold.1 w h)

end Cslib.Language
