/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.RegularShuffle
public import CSLibExt.Computability.Languages.RegularSubstitution

/-!
# Scattered subsequences and supersequences of regular languages

Both hulls use `List.Sublist`: a subsequence keeps letters in their original order,
but need not keep consecutive positions.
-/

@[expose] public section

namespace Cslib.Language

variable {α : Type*}

/-- **Scattered-subsequence hull.** The hull of a language $L$ consists of the words obtained
by deleting zero or more letters, in arbitrary positions, from a word of $L$.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, Exercise 6(p),
printed p. 19 (PDF p. 78),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>,
for the finite-alphabet definition. -/
def subsequenceHull (L : Language α) : Language α :=
  {u | ∃ w ∈ L, u.Sublist w}

/-- **Scattered-supersequence hull.** The hull of a language $L$ consists of the words that
contain some word of $L$ as a subsequence, not necessarily in consecutive positions.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, Exercise 6(q),
printed p. 19 (PDF p. 78),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>,
for the finite-alphabet definition. -/
def supersequenceHull (L : Language α) : Language α :=
  {w | ∃ u ∈ L, u.Sublist w}

@[simp] theorem mem_subsequenceHull {L : Language α} {u : List α} :
    u ∈ subsequenceHull L ↔ ∃ w ∈ L, u.Sublist w := Iff.rfl

@[simp] theorem mem_supersequenceHull {L : Language α} {w : List α} :
    w ∈ supersequenceHull L ↔ ∃ u ∈ L, u.Sublist w := Iff.rfl

private theorem sublist_iff_mem_prod {u w : List α} :
    u.Sublist w ↔ u ∈ (w.map fun a ↦ 1 + ({[a]} : Language α)).prod := by
  induction w generalizing u with
  | nil => simp
  | cons a w ih =>
    rw [List.sublist_cons_iff, List.map_cons, List.prod_cons, add_mul, one_mul, Language.mem_add,
      Language.mem_mul, ih]
    constructor
    · rintro (h | ⟨v, rfl, h⟩)
      · exact .inl h
      · exact .inr ⟨[a], rfl, v, ih.mp h, rfl⟩
    · rintro (h | ⟨_, rfl, v, hv, rfl⟩)
      · exact .inl h
      · exact .inr ⟨v, rfl, ih.mpr hv⟩

theorem subsequenceHull_eq_substitution (L : Language α) :
    subsequenceHull L = substitution L (fun a ↦ 1 + {[a]}) := by
  ext u
  simp only [mem_subsequenceHull, mem_substitution, sublist_iff_mem_prod]

private theorem sublist_iff_exists_shuffle {u w : List α} :
    u.Sublist w ↔ ∃ v, IsShuffle u v w := by
  constructor
  · intro h
    induction h with
    | slnil => exact ⟨[], .nil⟩
    | cons a _ ih =>
      obtain ⟨v, hv⟩ := ih
      exact ⟨a :: v, .right a hv⟩
    | cons_cons a _ ih =>
      obtain ⟨v, hv⟩ := ih
      exact ⟨v, .left a hv⟩
  · rintro ⟨v, h⟩
    induction h with
    | nil => exact .slnil
    | left a _ ih => exact .cons_cons a ih
    | right a _ ih => exact .cons a ih

theorem supersequenceHull_eq_shuffle (L : Language α) : supersequenceHull L = shuffle L ⊤ := by
  ext w
  have mem_all (v : List α) : v ∈ (⊤ : Language α) := trivial
  simp [mem_shuffle, sublist_iff_exists_shuffle, mem_all]

/-- **The scattered-subsequence hull of a regular language is regular.** Over a finite alphabet,
if $L$ is regular, then the language of all subsequences of words of $L$ is regular.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, Exercise 6(p), p. 19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for regularity after taking all scattered subsequences. The finite-alphabet
result for a regular starting language is proved here by substitution. -/
theorem IsRegular.subsequenceHull [Finite α] {L : Language α} (hL : L.IsRegular) :
    (subsequenceHull L).IsRegular := by
  rw [subsequenceHull_eq_substitution]
  exact IsRegular.substitution hL fun a ↦ IsRegular.add IsRegular.one (IsRegular.char a)

/-- **The scattered-supersequence hull of a regular language is regular.** Over any alphabet,
if $L$ is regular, then the language of all words containing a word of $L$ as a subsequence
is regular.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, Exercise 6(q), p. 19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for regularity after taking scattered supersequences over a finite alphabet.
The arbitrary-alphabet result follows here by shuffle. -/
theorem IsRegular.supersequenceHull {L : Language α} (hL : L.IsRegular) :
    (supersequenceHull L).IsRegular := by
  rw [supersequenceHull_eq_shuffle]
  exact IsRegular.shuffle hL IsRegular.top

end Cslib.Language
