/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.StringMatching.AhoCorasick
public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Interval.Finset.Nat
import CSLibExt.Algorithms.Lean.StringMatching.Occurrences

/-!
# Aho–Corasick automata for motif counting

For a list `W` of keywords over an alphabet `α`, the Aho–Corasick automaton of `W` is the
deterministic automaton whose states are the empty word and the prefixes of the keywords
(`State W`, a finite type), with the empty word as start state, the keywords as accepting states,
and the longest-prefix-suffix rule as transition: from a state `u` on a letter `a` it moves to the
longest suffix of the word `u a` that is a state (`automaton W`, a Mathlib `DFA`). Lladser,
Betterton and Knight use it to count the occurrences of several, possibly overlapping, motifs in
a sequence, and to embed these counts in a Markov chain when the sequence is random.

The transition is the specified state `stateSpec` of
`CSLibExt.Algorithms.Lean.StringMatching.AhoCorasick`, so the state reached after reading a word
`x` is `stateSpec W x` (`val_eval`), and the occurrences of a keyword are read off it through
`reportsSpec_iff_occurs`. The keywords form a list, whose entries are the keyword set; the
alphabet is any type with decidable equality.

## Main definitions

* `State W`: the states, the empty word and the prefixes of the keywords; a finite type.
* `automaton W`: the Aho–Corasick automaton of `W`.

## Main results

* `automaton_counts_keyword_occurrences`: the transition is the longest-prefix-suffix rule; after
  reading a word `x` the automaton is in the longest state that is a suffix of `x`; and for a
  nonempty keyword `w`, the first `i` letters of a text `x` end with `w` exactly when the state
  reached after them ends with `w`, so the number of occurrences of `w` in `x`, overlaps counted,
  is the number of positions `1 ≤ i ≤ |x|` at which the state ends with `w`.

## References

* M. E. Lladser, M. D. Betterton and R. Knight, *Multiple pattern matching: a Markov chain
  approach*, arXiv:0704.3221 (2007), Section 4.5; published in Journal of Mathematical Biology 56
  (2008), 51–92.
* A. V. Aho and M. J. Corasick, *Efficient string matching: an aid to bibliographic search*,
  Communications of the ACM 18 (1975), 333–340.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Motifs.AhoCorasick

open Cslib.Algorithms.Lean.StringMatching
open Cslib.Algorithms.Lean.StringMatching.AhoCorasick

universe u

variable {α : Type u} [DecidableEq α]

/-- **States of the Aho–Corasick automaton.** For a list `W` of keywords over an alphabet `α`,
`State W` is the type of the words over `α` that are empty or a prefix of some keyword in `W`.

Source: M. E. Lladser, M. D. Betterton and R. Knight, arXiv:0704.3221 (2007), Section 4.5,
definition of Aho–Corasick automata. -/
abbrev State (W : List (List α)) : Type u :=
  {s : List α // s = [] ∨ IsPatternPrefix W s}

-- The states are the entries of the finite list of the empty word and the prefixes of the
-- keywords.
instance (W : List (List α)) : Fintype (State W) :=
  Fintype.subtype ([] :: W.flatMap List.inits).toFinset fun u => by
    simp [IsPatternPrefix, List.mem_inits]

/-- **Aho–Corasick automaton.** For a list `W` of keywords over an alphabet `α`, `automaton W` is
the deterministic automaton (a Mathlib `DFA`) with states `State W`, start state the empty word,
accepting states the keywords, and transition from a state `u` on a letter `a` to
`stateSpec W (u ++ [a])`, the longest suffix of the word `u a` that is empty or a prefix of some
keyword.

Source: M. E. Lladser, M. D. Betterton and R. Knight, arXiv:0704.3221 (2007), Section 4.5,
definition of Aho–Corasick automata, after A. V. Aho and M. J. Corasick, Communications of the
ACM 18 (1975), 333–340. -/
def automaton (W : List (List α)) : DFA α (State W) where
  step u a := ⟨stateSpec W (u.1 ++ [a]), stateSpec_isPrefix W _⟩
  start := ⟨[], Or.inl rfl⟩
  accept := {u | u.1 ∈ W}

/-! ### Runs of the automaton -/

-- The state reached after reading `x` is the specified state of `x`.
theorem val_eval (W : List (List α)) (x : List α) :
    ((automaton W).eval x).1 = stateSpec W x := by
  induction x using List.reverseRecOn with
  | nil => simp [automaton, stateSpec]
  | append_singleton x a ih =>
    rw [DFA.eval_append_singleton]
    change stateSpec W (((automaton W).eval x).1 ++ [a]) = stateSpec W (x ++ [a])
    rw [ih, stateSpec_stateSpec_append_singleton]

-- The state whose word is `stateSpec W y` is the longest state that is a suffix of `y`.
theorem mk_stateSpec_eq_iff (W : List (List α)) (y : List α) (u : State W) :
    (⟨stateSpec W y, stateSpec_isPrefix W y⟩ : State W) = u ↔
      u.1 <:+ y ∧ ∀ v : State W, v.1 <:+ y → v.1.length ≤ u.1.length := by
  rw [Subtype.ext_iff, stateSpec_eq_iff]
  simp only [u.2, true_and]
  exact ⟨fun h => ⟨h.1, fun v hv => h.2 v.1 v.2 hv⟩,
    fun h => ⟨h.1, fun s hs hsy => h.2 ⟨s, hs⟩ hsy⟩⟩

-- For a nonempty keyword `w` and `1 ≤ i ≤ |x|`, the first `i` letters of `x` end with `w` iff the
-- state reached after them ends with `w`.
theorem suffix_take_iff_suffix_eval {W : List (List α)} {w : List α} (hw : w ∈ W) (hne : w ≠ [])
    {x : List α} {i : ℕ} (hi : 1 ≤ i) (hix : i ≤ x.length) :
    w <:+ x.take i ↔ w <:+ ((automaton W).eval (x.take i)).1 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hj : j < x.length := by omega
  rw [val_eval]
  have h := reportsSpec_iff_occurs hw hne hj
  unfold ReportsSpec at h
  constructor
  · intro hsuf
    obtain ⟨pre, hpre⟩ := hsuf
    exact (h.mpr ⟨pre, hpre.symm⟩).2.2.2
  · intro hsuf
    obtain ⟨pre, hpre⟩ := h.mp ⟨hj, hw, hne, hsuf⟩
    exact ⟨pre, hpre.symm⟩

/-! ### Counting keyword occurrences -/

/-- **The Aho–Corasick automaton counts keyword occurrences.** Let `W` be a list of keywords over
an alphabet `α` and `automaton W` its Aho–Corasick automaton, whose states (`State W`) are the
empty word and the prefixes of the keywords, with the empty word as start state `q`. Write
`f(u, a)` for its transition and `f(q, x) = (automaton W).eval x` for the state it reaches from
`q` after reading the word `x` letter by letter. Then:

1. for states `u` and `v` and a letter `a`, `f(u, a) = v` if and only if `v` is the longest state
   such that the word `u a` ends with `v` (the longest-prefix-suffix rule);
2. for every word `x` and state `u`, `f(q, x) = u` if and only if `u` is the longest state that is
   a suffix of `x`;
3. for every nonempty keyword `w ∈ W` and every word `x = x₁ ⋯ xₙ`: for `1 ≤ i ≤ n`, `w` occurs in
   `x` ending at position `i`, that is, `x₁ ⋯ xᵢ` ends with `w`, if and only if `f(q, x₁ ⋯ xᵢ)`
   lies in `S(w)`, the set of all states, keyword or not, that end with `w`; and the number of
   occurrences of `w` in `x`, overlaps counted (the length of `occurrences w x`, the list of the
   offsets at which `w` occurs), equals the number of positions `i ∈ {1, …, n}` with
   `f(q, x₁ ⋯ xᵢ) ∈ S(w)`. Consecutive positions in `S(w)` all count, and the start state, before
   any letter is read, is not counted.

Lladser, Betterton and Knight state clause 2 as Lemma 4.3. Their Theorem 4.4 counts the visits to
the set of keywords that end with `w`; clause 3 counts the visits to all states that end with `w`
and follows from Lemma 4.3 by the argument of their proof of Theorem 4.4. Counting keywords only
can miss occurrences: for `W = {a, bac}` and `x = ba`, after reading `ba` the automaton is in the
state `ba`, which ends with `a`, and it never visits the keyword `a`.

Source: M. E. Lladser, M. D. Betterton and R. Knight, arXiv:0704.3221 (2007), Section 4.5,
Lemma 4.3 and the proof of Theorem 4.4. -/
theorem automaton_counts_keyword_occurrences (W : List (List α)) :
    (∀ (u : State W) (a : α) (v : State W), (automaton W).step u a = v ↔
      v.1 <:+ u.1 ++ [a] ∧ ∀ v' : State W, v'.1 <:+ u.1 ++ [a] → v'.1.length ≤ v.1.length) ∧
    (∀ (x : List α) (u : State W), (automaton W).eval x = u ↔
      u.1 <:+ x ∧ ∀ v : State W, v.1 <:+ x → v.1.length ≤ u.1.length) ∧
    ∀ w ∈ W, w ≠ [] → ∀ x : List α,
      (∀ i, 1 ≤ i → i ≤ x.length →
        (w <:+ x.take i ↔ w <:+ ((automaton W).eval (x.take i)).1)) ∧
      (occurrences w x).length =
        ((Finset.Icc 1 x.length).filter fun i => w <:+ ((automaton W).eval (x.take i)).1).card := by
  refine ⟨fun u a v => mk_stateSpec_eq_iff W (u.1 ++ [a]) v, fun x u => ?_,
    fun w hw hne x => ⟨fun i hi hix => suffix_take_iff_suffix_eval hw hne hi hix, ?_⟩⟩
  · rw [← mk_stateSpec_eq_iff W x u]
    exact ⟨fun h => h ▸ Subtype.ext (val_eval W x).symm,
      fun h => h ▸ Subtype.ext (val_eval W x)⟩
  · rw [length_occurrences_eq_card_suffix_take hne x]
    congr 1
    refine Finset.filter_congr fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    exact suffix_take_iff_suffix_eval hw hne hi.1 hi.2

end Cslib.Bioinformatics.Motifs.AhoCorasick
