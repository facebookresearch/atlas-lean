/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Cslib.Computability.Languages.RegularLanguage

/-!
# Regular expressions without the empty-set symbol

In the expression syntax used here, the empty word is `epsilon` and a nonempty literal word
can be represented by concatenated `char` leaves.

Source: J. Erickson, *Models of Computation* (28 December 2018), Lecture 2, §§2.1, 2.3, and
Lemmas 2.4–2.5, pp. 1–3 and 7–9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The finite-alphabet
setting and literal-word syntax are the lecture's. The elimination proof for expressions over
arbitrary alphabets is given here.
-/

@[expose] public section

namespace RegularExpression

variable {α : Type*}

/-- **Absence of the empty-set symbol.** A regular expression over $\alpha$ is zero-free
if no leaf of its syntax tree is the empty-language constant $\varnothing$. The empty-word
constant $\varepsilon$ and all letters are allowed.

Source: J. Erickson, [*Models of
Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf), Spring
2018 notes, last updated December 28, 2018, Lecture 2, Lemma 2.4, p. 7, for the syntactic
condition. -/
def ZeroFree : RegularExpression α → Prop
  | .zero => False
  | .epsilon | .char _ => True
  | .plus r s | .comp r s => r.ZeroFree ∧ s.ZeroFree
  | .star r => r.ZeroFree

/-- **Zero-free expressions denote nonempty languages.** Over any alphabet, if the regular
expression $r$ does not contain $\varnothing$, then some word belongs to $L(r)$.

Source: J. Erickson, [*Models of
Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf), Spring
2018 notes, last updated December 28, 2018, Lecture 2, Lemma 2.4, p. 7, for finite alphabets;
the unrestricted alphabet is proved here. -/
theorem ZeroFree.matches_nonempty {r : RegularExpression α} (h : r.ZeroFree) :
    Set.Nonempty r.matches' := by
  induction r with
  | zero => exact h.elim
  | epsilon => exact ⟨[], Language.nil_mem_one⟩
  | char a => exact ⟨[a], rfl⟩
  | plus r s ihr _ =>
    obtain ⟨u, hu⟩ := ihr h.1
    exact ⟨u, Or.inl hu⟩
  | comp r s ihr ihs =>
    obtain ⟨u, hu⟩ := ihr h.1
    obtain ⟨v, hv⟩ := ihs h.2
    exact ⟨u ++ v, Language.append_mem_mul hu hv⟩
  | star r _ => exact ⟨[], Language.nil_mem_kstar _⟩

private theorem eq_zero_or_exists_zeroFree (r : RegularExpression α) :
    r.matches' = 0 ∨ ∃ s : RegularExpression α, s.ZeroFree ∧ s.matches' = r.matches' := by
  induction r with
  | zero => exact Or.inl rfl
  | epsilon => exact Or.inr ⟨1, trivial, rfl⟩
  | char a => exact Or.inr ⟨char a, trivial, rfl⟩
  | plus r s ihr ihs =>
    rcases ihr with hr | ⟨r', hr', er⟩ <;> rcases ihs with hs | ⟨s', hs', es⟩
    · exact Or.inl (by simp [hr, hs])
    · exact Or.inr ⟨s', hs', by simp [hr, es]⟩
    · exact Or.inr ⟨r', hr', by simp [er, hs]⟩
    · exact Or.inr ⟨r' + s', ⟨hr', hs'⟩, by simp [er, es]⟩
  | comp r s ihr ihs =>
    rcases ihr with hr | ⟨r', hr', er⟩
    · exact Or.inl (by simp [hr])
    rcases ihs with hs | ⟨s', hs', es⟩
    · exact Or.inl (by simp [hs])
    exact Or.inr ⟨r' * s', ⟨hr', hs'⟩, by simp [er, es]⟩
  | star r ihr =>
    rcases ihr with hr | ⟨r', hr', er⟩
    · exact Or.inr ⟨1, trivial, by simp [hr]⟩
    · exact Or.inr ⟨r'.star, hr', by simp [er]⟩

/-- **Eliminating the empty-set symbol.** Let $r$ be a regular expression over any alphabet.
If $L(r)$ contains a word, there is an expression $s$ over the same alphabet with no occurrence
of $\varnothing$ and with $L(s)=L(r)$.

Source: J. Erickson, *Models of Computation* (28 December 2018), Lecture 2, proof of Lemma
2.5, pp. 8–9, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The
proof treats a nonempty language denoted by an expression over the lecture's finite alphabet.
The elimination result over an arbitrary alphabet is proved here. -/
theorem exists_zeroFree_of_nonempty {r : RegularExpression α} (h : Set.Nonempty r.matches') :
    ∃ s : RegularExpression α, s.ZeroFree ∧ s.matches' = r.matches' :=
  (eq_zero_or_exists_zeroFree r).resolve_left h.ne_empty

end RegularExpression

/-- **Zero-free representation of a nonempty regular language.** If $L$ is a nonempty regular
language over a finite alphabet $\alpha$, there is a regular expression $r$ over $\alpha$ that
contains no $\varnothing$ and denotes $L$.

Source: J. Erickson, [*Models of
Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf), Spring
2018 notes, last updated December 28, 2018, Lecture 2, Lemma 2.5, pp. 8–9. -/
theorem Cslib.Language.IsRegular.exists_zeroFree_regex {α : Type*} [Finite α] {L : Language α}
    (hL : L.IsRegular) (hne : Set.Nonempty L) :
    ∃ r : RegularExpression α, r.ZeroFree ∧ r.matches' = L := by
  obtain ⟨s, rfl⟩ := IsRegular.iff_regex.mp hL
  exact RegularExpression.exists_zeroFree_of_nonempty hne
