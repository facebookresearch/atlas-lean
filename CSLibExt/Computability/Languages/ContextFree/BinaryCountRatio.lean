/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.ContextFreeGrammar
import CSLibExt.Computability.Automata.VisiblyPushdown
import CSLibExt.Computability.Languages.ContextFree.RightQuotient

/-!
# Binary languages with a prescribed count ratio

Write $E$ for the language of words with equally many zeros and ones. Replacing each one by $k$
ones reduces the ratio test to membership in $E$. For the unequal-count test, a word has more
zeros than ones exactly when appending a nonempty run of ones can put it in $E$. Interchanging
the bits handles the other strict inequality. These are right quotients by regular languages,
so the argument requires no closure under complement.

The source asks for grammars at $k=2$. The theorems establish existence of ordinary context-free
grammars using grammar closure results, rather than specifying separate lists of productions.

Source: Jeff Erickson, [*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
Spring 2018, Lecture 5, “Context-Free Languages and Grammars”, Exercise 1(c,d), p. 19
(PDF p. 100; December 28, 2018 compilation).
-/

public section

namespace Cslib.Language

open Cslib.Automata.VisiblyPushdown

private def expandOne (k : ℕ) : Bool → List Bool
  | false => [false]
  | true => List.replicate k true

private theorem counts_expandOne (k : ℕ) (w : List Bool) :
    ((w.map (expandOne k)).flatten.count false = w.count false) ∧
    ((w.map (expandOne k)).flatten.count true = k * w.count true) := by
  induction w with
  | nil => simp
  | cons b w ih =>
    cases b <;> simp [expandOne, List.count_replicate, ih, Nat.mul_add, Nat.add_comm]

private def nonemptyRun (b : Bool) : Language Bool :=
  {[b]} * KStar.kstar {[b]}

private theorem mem_nonemptyRun {b : Bool} {s : List Bool} :
    s ∈ nonemptyRun b ↔ ∃ n, s = b :: List.replicate n b := by
  simp only [nonemptyRun, Language.mem_mul, Language.mem_singleton, mem_kstar_singleton]
  constructor
  · rintro ⟨_, rfl, _, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨[b], rfl, _, ⟨n, rfl⟩, rfl⟩

private theorem mem_runQuotient (b : Bool) (w : List Bool) :
    w ∈ rightQuotientLang equalLetterCounts (nonemptyRun b) ↔ w.count b < w.count (!b) := by
  rw [mem_rightQuotientLang]
  constructor
  · rintro ⟨s, hs, hw⟩
    obtain ⟨n, rfl⟩ := mem_nonemptyRun.mp hs
    change (w ++ _).count false = (w ++ _).count true at hw
    cases b <;> simp [List.count_replicate] at hw ⊢ <;> omega
  · intro h
    refine ⟨_, mem_nonemptyRun.mpr ⟨w.count (!b) - w.count b - 1, rfl⟩, ?_⟩
    change (w ++ _).count false = (w ++ _).count true
    cases b <;> simp [List.count_replicate] at h ⊢ <;> omega

private theorem unequalCounts_isContextFree :
    Language.IsContextFree {w : List Bool | w.count false ≠ w.count true} := by
  have h (b : Bool) := IsContextFree.rightQuotientLang equalLetterCounts_isContextFree
    (R := nonemptyRun b) (IsRegular.mul (IsRegular.char b) (IsRegular.kstar (IsRegular.char b)))
  refine (congrArg Language.IsContextFree ?_).mpr (IsContextFree.add (h false) (h true))
  ext w
  rw [Language.mem_add, mem_runQuotient, mem_runQuotient]
  change w.count false ≠ w.count true ↔ w.count false < w.count true ∨ w.count true < w.count false
  omega

/-- **A fixed multiple of the one count.** For each $k\in\mathbb N$, the binary words with
exactly $k$ zeros per one form a context-free language, without restrictions on letter order.
Here `false` denotes zero and `true` denotes one.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 5, Exercise 1(c), p. 19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for a grammar when the zero count is twice the one count. Existence for every
natural multiplier, including zero, is proved here using an inverse homomorphism. -/
theorem isContextFree_count_false_eq_mul_count_true (k : ℕ) :
    Language.IsContextFree {w : List Bool | w.count false = k * w.count true} := by
  refine (congrArg Language.IsContextFree ?_).mpr
    (IsContextFree.preimage_hom equalLetterCounts_isContextFree (expandOne k))
  ext w
  change _ ↔ (w.map (expandOne k)).flatten.count false = (w.map (expandOne k)).flatten.count true
  rw [(counts_expandOne k w).1, (counts_expandOne k w).2]
  rfl

/-- **Failure of a fixed count ratio.** For each $k\in\mathbb N$, the binary words whose number
of zeros differs from $k$ times their number of ones form a context-free language, in arbitrary
letter order. Here `false` denotes zero and `true` denotes one.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 5, Exercise 1(d), p. 19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for a grammar when the zero count differs from twice the one count. Existence
for arbitrary natural multipliers is proved here without assuming closure of context-free
languages under complement. -/
theorem isContextFree_count_false_ne_mul_count_true (k : ℕ) :
    Language.IsContextFree {w : List Bool | w.count false ≠ k * w.count true} := by
  refine (congrArg Language.IsContextFree ?_).mpr
    (IsContextFree.preimage_hom unequalCounts_isContextFree (expandOne k))
  ext w
  change _ ↔ (w.map (expandOne k)).flatten.count false ≠ (w.map (expandOne k)).flatten.count true
  rw [(counts_expandOne k w).1, (counts_expandOne k w).2]
  rfl

end Cslib.Language
