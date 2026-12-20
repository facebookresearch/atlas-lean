/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.KarpLubyDefs
import Mathlib.Tactic

/-! # DNF witness extraction -/

@[expose] public section

namespace TermWitness

open MetaMathlibExt.Complexity.KeyTheorems.KarpLuby

/-- **Assignment described by the positive literals of a term.**
A variable is true precisely when the term lists it positively. Thus a term represents a
finite witness even though assignments may be queried at any natural index.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 6.8(1), pp. 237–238,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This witness choice
is part of the algorithm proved here. -/
def assign (t : List (Nat × Bool)) (i : Nat) : Bool := decide ((i,true) ∈ t)

private def checks (t : List (Nat × Bool)) := t.all fun p => assign t p.1 == p.2

private theorem checks_iff (t : List (Nat × Bool)) : checks t = true ↔
    ∃ v : Nat → Bool, ∀ p ∈ t, v p.1 = p.2 := by
  constructor
  · intro h; exact ⟨assign t,by simpa [checks] using h⟩
  · rintro ⟨v,h⟩; apply List.all_eq_true.mpr; rintro ⟨i,b⟩ hb
    cases b with
    | true => simp [assign,hb]
    | false =>
      have no : (i,true) ∉ t := by
        intro ht; have x := h _ ht; have y := h _ hb
        change v i = true at x; change v i = false at y; simp_all
      simp [assign,no]

/-- **Search a DNF for a term that supplies its own satisfying assignment.**
Scan terms in order and keep the first one whose literals all hold under its positive-list
assignment. No term is returned for the empty formula; an empty term always qualifies.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 6.8(1), pp. 237–238,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The text poses the
decision problem; the witness-returning scan is given here. -/
@[no_expose] def search (f : List (List (Nat × Bool))) := f.find? checks

/-- **The witness search decides satisfiability.**
A returned term produces an assignment satisfying the input disjunction. The search returns
nothing exactly when every assignment fails, without assuming terms are nonempty, sorted,
free of repetitions, or consistent.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 6.8(1), pp. 237–238,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The proof refers to
the existing list-of-terms semantics. -/
theorem correctness (f : List (List (Nat × Bool))) :
    (∀ t, search f = some t → dnfSat (assign t) f) ∧
    (search f = none ↔ ¬∃ v, dnfSat v f) := by
  constructor
  · intro t ht
    have h : checks t = true := List.find?_some ht
    exact ⟨t,List.mem_of_find?_eq_some ht,by simpa [checks] using h⟩
  · unfold search
    rw [List.find?_eq_none]
    constructor
    · rintro h ⟨v,t,ht,hv⟩; have ok := (checks_iff t).2 ⟨v,hv⟩; simpa [ok] using h t ht
    · intro h t ht; cases e : checks t with
      | false => simp
      | true => obtain ⟨v,hv⟩ := (checks_iff t).1 e; exact (h ⟨v,t,ht,hv⟩).elim

end TermWitness
