/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.RegularQuotient
import Cslib.Computability.Languages.RegularLanguage

/-!
# Extremal words for the prefix, suffix and factor orders

Here a factor is contiguous. A proper factor leaves a nonempty word on at least one side.
-/

public section

namespace Cslib.Language

variable {α : Type*} {L : Language α}

private theorem regular_nonempty_words : Language.IsRegular {u : List α | u ≠ []} :=
  (IsRegular.one (Symbol := α)).compl

private theorem regular_inside (A B : Language α) (h : L.IsRegular) :
    Language.IsRegular {w : List α | ∃ u ∈ A, ∃ v ∈ B, u ++ w ++ v ∈ L} := by
  exact IsRegular.leftQuotientSet (IsRegular.rightQuotientSet h B) A

private theorem regular_outside {A B : Language α} (a : A.IsRegular) (h : L.IsRegular)
    (b : B.IsRegular) : Language.IsRegular {w : List α | ∃ u ∈ A, ∃ x ∈ L, ∃ v ∈ B,
      u ++ x ++ v = w} := by
  refine (congrArg Language.IsRegular ?_).mpr (IsRegular.mul (IsRegular.mul a h) b)
  ext w
  simp only [Language.mem_mul]
  constructor
  · rintro ⟨u, hu, x, hx, v, hv, rfl⟩
    exact ⟨u ++ x, ⟨u, hu, x, hx, rfl⟩, v, hv, rfl⟩
  · rintro ⟨_, ⟨u, hu, x, hx, rfl⟩, v, hv, rfl⟩
    exact ⟨u, hu, x, hx, v, hv, rfl⟩

/-- **Prefix-maximal words.** The words in a regular language $L$ admitting no nonempty
right extension in $L$ form a regular language.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, Exercise 6(j), p. 18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for regularity of prefix-maximal words over a finite alphabet. The
arbitrary-alphabet statement is proved here. -/
theorem IsRegular.prefix_maximal_words (h : L.IsRegular) :
    Language.IsRegular {w : List α | w ∈ L ∧ ∀ v, w ++ v ∈ L → v = []} := by
  classical
  have q := IsRegular.rightQuotientSet h ({v | v ≠ []} : Language α)
  refine (congrArg Language.IsRegular ?_).mpr (h.inf q.compl)
  ext w
  change (_ ∧ _) ↔ _ ∧ ¬ ∃ v : List α, v ≠ [] ∧ w ++ v ∈ L
  constructor
  · rintro ⟨hw, hall⟩
    exact ⟨hw, fun ⟨v, hv, he⟩ => hv (hall v he)⟩
  · rintro ⟨hw, hn⟩
    refine ⟨hw, fun v he => ?_⟩
    by_contra hv
    exact hn ⟨v, hv, he⟩

/-- **Suffix-minimal words.** The words in a regular language $L$ with no proper suffix
in $L$ form a regular language.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, Exercise 6(k), p. 18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for regularity of suffix-minimal words over a finite alphabet. The
arbitrary-alphabet statement is proved here. -/
theorem IsRegular.suffix_minimal_words (h : L.IsRegular) :
    Language.IsRegular {w : List α | w ∈ L ∧ ∀ u v, u ++ v = w → v ∈ L → u = []} := by
  classical
  have q := IsRegular.mul (regular_nonempty_words (α := α)) h
  refine (congrArg Language.IsRegular ?_).mpr (h.inf q.compl)
  ext w
  change (_ ∧ _) ↔ w ∈ L ∧ ¬ ∃ u : List α, u ≠ [] ∧ ∃ v ∈ L, u ++ v = w
  constructor
  · rintro ⟨hw, hall⟩
    exact ⟨hw, fun ⟨u, hu, v, hv, he⟩ => hu (hall u v he hv)⟩
  · rintro ⟨hw, hn⟩
    refine ⟨hw, fun u v he hv => ?_⟩
    by_contra hu
    exact hn ⟨u, hu, v, hv, he⟩

/-- **Factor-minimal words.** The words of a regular language $L$ having no proper
contiguous factor in $L$ form a regular language.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, Exercise 6(l), p. 19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for regularity of words minimal for contiguous factors over a finite alphabet.
The arbitrary-alphabet statement is proved here. -/
theorem IsRegular.factor_minimal_words (h : L.IsRegular) :
    Language.IsRegular {w : List α | w ∈ L ∧
      ∀ u x v, u ++ x ++ v = w → x ∈ L → u = [] ∧ v = []} := by
  classical
  have left := regular_outside (regular_nonempty_words (α := α)) h IsRegular.top
  have right := regular_outside IsRegular.top h (regular_nonempty_words (α := α))
  refine (congrArg Language.IsRegular ?_).mpr (h.inf (left.add right).compl)
  ext w
  change (_ ∧ _) ↔ _ ∧ ¬ ((∃ u : List α, u ≠ [] ∧ ∃ x ∈ L, ∃ v ∈ (⊤ : Language α),
    u ++ x ++ v = w) ∨ (∃ u ∈ (⊤ : Language α), ∃ x ∈ L, ∃ v : List α, v ≠ [] ∧ u ++ x ++ v = w))
  constructor
  · rintro ⟨hw, hall⟩
    refine ⟨hw, ?_⟩
    rintro (⟨u, hu, x, hx, v, _, he⟩ | ⟨u, _, x, hx, v, hv, he⟩)
    · exact hu (hall u x v he hx).1
    · exact hv (hall u x v he hx).2
  · rintro ⟨hw, hn⟩
    refine ⟨hw, fun u x v he hx => ⟨?_, ?_⟩⟩
    · by_contra hu
      exact hn (Or.inl ⟨u, hu, x, hx, v, trivial, he⟩)
    · by_contra hv
      exact hn (Or.inr ⟨u, trivial, x, hx, v, hv, he⟩)

/-- **Factor-maximal words.** The words of a regular language $L$ that are not proper
contiguous factors of any other word of $L$ form a regular language.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, Exercise 6(m), p. 19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for regularity of words maximal for contiguous factors over a finite alphabet.
The arbitrary-alphabet statement is proved here. -/
theorem IsRegular.factor_maximal_words (h : L.IsRegular) :
    Language.IsRegular {w : List α | w ∈ L ∧ ∀ u v, u ++ w ++ v ∈ L → u = [] ∧ v = []} := by
  classical
  have left := regular_inside ({u | u ≠ []} : Language α) ⊤ h
  have right := regular_inside ⊤ ({v | v ≠ []} : Language α) h
  refine (congrArg Language.IsRegular ?_).mpr (h.inf (left.add right).compl)
  ext w
  change (_ ∧ _) ↔ _ ∧ ¬ ((∃ u : List α, u ≠ [] ∧ ∃ v ∈ (⊤ : Language α), u ++ w ++ v ∈ L) ∨
    (∃ u ∈ (⊤ : Language α), ∃ v : List α, v ≠ [] ∧ u ++ w ++ v ∈ L))
  constructor
  · rintro ⟨hw, hall⟩
    refine ⟨hw, ?_⟩
    rintro (⟨u, hu, v, _, he⟩ | ⟨u, _, v, hv, he⟩)
    · exact hu (hall u v he).1
    · exact hv (hall u v he).2
  · rintro ⟨hw, hn⟩
    refine ⟨hw, fun u v he => ⟨?_, ?_⟩⟩
    · by_contra hu
      exact hn (Or.inl ⟨u, hu, v, trivial, he⟩)
    · by_contra hv
      exact hn (Or.inr ⟨u, trivial, v, hv, he⟩)

end Cslib.Language
