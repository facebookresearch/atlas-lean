/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Yields

/-!
# Binary tallies across a separator

Digits are tagged by `some`; `none` denotes the separator. The right side can either
record the left zero count in unary or record it by ones interspersed with arbitrary zeros.
-/

@[expose] public section

namespace Cslib.Language

local notation "S" => Symbol.nonterminal (T := Option Bool) ()
local notation "bit(" b ")" => Symbol.terminal (N := Unit) (some b)
local notation "sep" => Symbol.terminal (T := Option Bool) (N := Unit) none

/-- **Single-nonterminal grammars for marked tallies.** Both grammars use $S\to\#\mid1S$.
With `false` the remaining rule is $S\to0S0$. With `true` the additional choices are
$S\to0S1\mid S0$. Here `none` is $\#$, and the two digits are tagged Booleans.

Source: Jeff Erickson,
[*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
Spring 2018, 28 December 2018 compilation, Lecture 5, Exercise 1(p) and (s), p. 19 (PDF
p. 100), specifies the two languages and asks for grammars. The exercise does not give these
productions; the Boolean selector and tagged separator implement the two solutions here. -/
abbrev markedTallyGrammar (b : Bool) : ContextFreeGrammar (Option Bool) where
  NT := Unit
  initial := ()
  rules := {⟨(), [sep]⟩, ⟨(), [bit(true), S]⟩, ⟨(), [bit(false), S, bit(b)]⟩} ∪
    (if b then {⟨(), [S, bit(false)]⟩} else ∅)

private def marked (x y : List Bool) : List (Option Bool) := x.map some ++ none :: y.map some

private theorem marked_snoc (x y : List Bool) (a : Bool) :
    marked x (y ++ [a]) = marked x y ++ [some a] := by simp [marked, List.append_assoc]

private def rightOK (b : Bool) (x y : List Bool) : Prop :=
  if b then x.count false = y.count true else y = List.replicate (x.count false) false

private def spec (b : Bool) : Language (Option Bool) :=
  {w | ∃ x y, rightOK b x y ∧ w = marked x y}

private theorem sound (b : Bool) : (markedTallyGrammar b).language ≤ spec b := by
  apply language_le_of_valuation (V := fun _ => spec b)
  intro r hr
  rcases Finset.mem_union.mp hr with hr | hr
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · intro w hw
      change w ∈ ({[none]} : Language (Option Bool)) * 1 at hw
      rw [mul_one] at hw
      exact ⟨[], [], by cases b <;> rfl, hw⟩
    · intro w hw
      change w ∈ ({[some true]} : Language (Option Bool)) * (spec b * 1) at hw
      rw [mul_one] at hw
      obtain ⟨_, rfl, _, ⟨x, y, h, rfl⟩, rfl⟩ := Language.mem_mul.mp hw
      exact ⟨true :: x, y, by simpa [rightOK] using h, rfl⟩
    · intro w hw
      change w ∈ ({[some false]} : Language (Option Bool)) *
        (spec b * ({[some b]} * 1)) at hw
      rw [mul_one] at hw
      obtain ⟨_, rfl, _, htail, rfl⟩ := Language.mem_mul.mp hw
      obtain ⟨_, ⟨x, y, h, rfl⟩, _, rfl, rfl⟩ := Language.mem_mul.mp htail
      refine ⟨false :: x, y ++ [b], ?_, ?_⟩
      · cases b <;> simp_all [rightOK, List.count_append, List.replicate_succ']
      · change some false :: (marked x y ++ [some b]) = some false :: marked x (y ++ [b])
        rw [marked_snoc]
  · cases b with
    | false => simp at hr
    | true =>
      have h : r = ⟨(), [S, bit(false)]⟩ := Finset.mem_singleton.mp hr
      subst r
      intro w hw
      change w ∈ spec true * ({[some false]} * 1) at hw
      rw [mul_one] at hw
      obtain ⟨_, ⟨x, y, h, rfl⟩, _, rfl, rfl⟩ := Language.mem_mul.mp hw
      exact ⟨x, y ++ [false], by simpa [rightOK, List.count_append] using h,
        (marked_snoc ..).symm⟩

private abbrev Generates (b : Bool) (w : List (Option Bool)) : Prop :=
  Yields (markedTallyGrammar b) [S] w

private theorem yields_mark (b : Bool) : Generates b [none] := by
  have hr : ⟨(), [sep]⟩ ∈ (markedTallyGrammar b).rules := by cases b <;> decide
  exact yields_of_rule hr (.terminal _ .nil)

private theorem yields_one {b : Bool} {w : List (Option Bool)} (h : Generates b w) :
    Generates b (some true :: w) := by
  have hr : ⟨(), [bit(true), S]⟩ ∈ (markedTallyGrammar b).rules := by cases b <;> decide
  exact yields_of_rule hr (.terminal _ h)

private theorem yields_pair {b : Bool} {w : List (Option Bool)} (h : Generates b w) :
    Generates b (some false :: (w ++ [some b])) := by
  have hr : ⟨(), [bit(false), S, bit(b)]⟩ ∈ (markedTallyGrammar b).rules := by cases b <;> decide
  exact yields_of_rule hr (.terminal _ (h.append (.terminal _ .nil)))

private theorem yields_zero {w : List (Option Bool)} (h : Generates true w) :
    Generates true (w ++ [some false]) := by
  have hr : ⟨(), [S, bit(false)]⟩ ∈ (markedTallyGrammar true).rules := by decide
  exact yields_of_rule hr (h.append (.terminal _ .nil))

private theorem unary_complete (x : List Bool) :
    Generates false (marked x (List.replicate (x.count false) false)) := by
  induction x with
  | nil => exact yields_mark false
  | cons a x ih =>
    cases a with
    | false =>
      simpa [marked, List.replicate_succ', List.append_assoc] using yields_pair ih
    | true => simpa [marked] using yields_one ih

private theorem cross_complete (x y : List Bool) (h : x.count false = y.count true) :
    Generates true (marked x y) := by
  induction x generalizing y with
  | nil =>
    induction y using List.reverseRecOn with
    | nil => exact yields_mark true
    | append_singleton y c ih =>
      cases c with
      | false =>
        rw [marked_snoc]
        exact yields_zero (ih (by simpa [List.count_append] using h))
      | true => simp [List.count_append] at h
  | cons a x ih =>
    cases a with
    | true => exact yields_one (ih y (by simpa using h))
    | false =>
      induction y using List.reverseRecOn with
      | nil => simp at h
      | append_singleton y c ihy =>
        cases c with
        | false =>
          rw [marked_snoc]
          exact yields_zero (ihy (by simpa [List.count_append] using h))
        | true =>
          change Generates true (some false :: marked x (y ++ [true]))
          rw [marked_snoc]
          exact yields_pair (ih y (by simpa [List.count_append] using h))

/-- **Unary certificate of a zero count.** The first grammar produces exactly a binary
prefix, a marker, and a suffix of zeros whose length equals the prefix's zero count.
Empty prefixes and empty suffixes are allowed whenever that equality holds.

Source: Jeff Erickson,
[*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
Spring 2018, 28 December 2018 compilation, Lecture 5, Exercise 1(p), p. 19 (PDF p. 100),
specifies the unary tally language as a grammar-construction problem. The equality for this
grammar is proved here by checking the rules and deriving the tally by induction on the prefix. -/
theorem markedTallyGrammar_unary_language : (markedTallyGrammar false).language =
    {w | ∃ x : List Bool,
      w = x.map some ++ none :: List.replicate (x.count false) (some false)} := by
  apply le_antisymm
  · intro w hw
    obtain ⟨x, y, (rfl : y = List.replicate (x.count false) false), rfl⟩ := sound false hw
    exact ⟨x, by simp [marked]⟩
  · rintro w ⟨x, rfl⟩
    exact mem_language_iff_yields.mpr (by simpa [marked] using unary_complete x)

/-- **Cross-marker balance of selected digits.** The second grammar produces precisely $x\#y$
with as many zeros in the binary word $x$ as ones in the binary word $y$.

Source: Jeff Erickson,
[*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
Spring 2018, 28 December 2018 compilation, Lecture 5, Exercise 1(s), p. 19 (PDF p. 100), asks
for a grammar for the cross-marker count condition. Correctness of these productions is proved
here: in the converse direction a final zero on the right can be peeled off, while a final one
can be paired with a leading zero on the left. -/
theorem markedTallyGrammar_cross_language : (markedTallyGrammar true).language =
    {w | ∃ x y : List Bool, x.count false = y.count true ∧
      w = x.map some ++ none :: y.map some} := by
  apply le_antisymm
  · exact sound true
  · rintro w ⟨x, y, h, rfl⟩
    exact mem_language_iff_yields.mpr (cross_complete x y h)

/-- **Exactly one separator.** Every terminal word of either marked-tally grammar contains
one occurrence of `none`.

Source: Jeff Erickson,
[*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
Spring 2018, 28 December 2018 compilation, Lecture 5, Exercise 1(p) and (s), p. 19 (PDF
p. 100), places one separator between binary strings in both specifications. This counting
statement is proved here from those word forms: no tagged digit equals `none`. -/
theorem markedTallyGrammar_count_separator {b : Bool} {w : List (Option Bool)}
    (hw : w ∈ (markedTallyGrammar b).language) : w.count none = 1 := by
  obtain ⟨x, y, -, rfl⟩ := sound b hw
  have h (u : List Bool) : (u.map some).count none = 0 :=
    List.count_eq_zero_of_not_mem (by simp)
  simp [marked, List.count_append, h]

end Cslib.Language
