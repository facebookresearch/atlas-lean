/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.StringMatching.AhoCorasick
public import CSLibExt.Bioinformatics.Motifs.AhoCorasick

@[expose] public section

namespace WantedExt.Biology.AhoCorasickOccurrenceCountWanted

open Cslib.Algorithms.Lean.StringMatching
open Cslib.Bioinformatics.Motifs.AhoCorasick

/-- The set `S(w)` of automaton states ending with the keyword `w`: the states `u` of
`automaton pats` — the empty word plus all prefixes of words in `pats` — whose word ends
with `w`. -/
def statesEndingWith {α : Type*} (pats : List (List α)) (w : List α) :
    Set (State pats) :=
  {u | w <:+ u.1}

/-- Membership in `statesEndingWith` is decidable, so the positions spent in `S(w)` can be counted
with `List.filter`. -/
instance statesEndingWith_decidable {α : Type*} [DecidableEq α] (pats : List (List α))
    (w : List α) (u : State pats) : Decidable (u ∈ statesEndingWith pats w) :=
  inferInstanceAs (Decidable (w <:+ u.1))

/-- **The Aho–Corasick automaton counts keyword occurrences.** Let `pats` model the finite
nonempty keyword set `W` (a list, hence finite; nonempty by `hw`) over the finite alphabet `α`
(`[Fintype α]`), and let `automaton pats` be its Aho–Corasick automaton: states `State pats`
(the empty word plus all prefixes of words in `pats`), start state the empty word, accepting
states the keywords, and transition the longest-prefix-suffix rule. Then the transition step
satisfies the longest-prefix-suffix rule; for every word `x` and state `u`, the run
`(automaton pats).eval x` — the transition extended letter by letter — equals `u` if and only
if `u` is the longest state that is a suffix of `x` (Lemma 4.3 of the source, which allows
empty keywords, so it sits outside the nonemptiness hypothesis); and, when every keyword is
nonempty (`W ⊆ A⁺`), for the keyword `w ∈ W` (`hw`) and the input word `text = x₁ ⋯ xₙ`: at
every position `i < n` (zero-based, i.e. one-based position `i + 1`), `w` occurs in `text`
ending at that position — the first `i + 1` symbols end with `w` — if and only if the run
after the first `i + 1` symbols lies in `S(w)`. Consequently the number of occurrences of `w`
as a substring of `text`, `(occurrences w text).length` (overlaps counted), equals the number
of positions `i < n` whose run state lies in `S(w)`: every visit to `S(w)` counts, including
consecutive visits, and the initial state before any symbol is not counted. The set `S(w)` of
*all* states ending with `w` is the page's correction of the printed Theorem 4.4, whose set of
keywords ending with `w` misses occurrences.

Sources: M. Lladser, M. D. Betterton and R. Knight, "Multiple pattern matching: A Markov chain
approach", arXiv:0704.3221 (2007), Section 4, Lemma 4.3 and Theorem 4.4 (with the `S(w)`
correction justified by the proof steps and Section 5, Theorem 5.1, Corollary 5.2),
https://doi.org/10.48550/arXiv.0704.3221; the automaton is from A. V. Aho and M. J. Corasick,
"Efficient string matching: an aid to bibliographic search", Comm. ACM 18 (1975), 333–340,
https://doi.org/10.1145/360825.360855; published version M. E. Lladser, M. D. Betterton and
R. Knight, "Multiple pattern matching: a Markov chain approach", J. Math. Biol. 56 (2008),
51–92, https://doi.org/10.1007/s00285-007-0109-3. -/
public theorem_wanted occurrenceCount_eq_stateVisitCount {α : Type*} [DecidableEq α]
    [Fintype α] (pats : List (List α)) (text : List α) (w : List α)
    (hw : w ∈ pats) :
    (∀ (u : State pats) (a : α) (v : State pats), (automaton pats).step u a = v ↔
      v.1 <:+ u.1 ++ [a] ∧
        ∀ v' : State pats, v'.1 <:+ u.1 ++ [a] → v'.1.length ≤ v.1.length) ∧
    (∀ (x : List α) (u : State pats), (automaton pats).eval x = u ↔
      u.1 <:+ x ∧ ∀ v : State pats, v.1 <:+ x → v.1.length ≤ u.1.length) ∧
    ((∀ p ∈ pats, p ≠ []) →
      (∀ i, i < text.length →
        (w <:+ text.take (i + 1) ↔
          (automaton pats).eval (text.take (i + 1)) ∈ statesEndingWith pats w)) ∧
      (occurrences w text).length =
        ((List.range text.length).filter
          (fun i => decide ((automaton pats).eval (text.take (i + 1)) ∈
            statesEndingWith pats w))).length)

end WantedExt.Biology.AhoCorasickOccurrenceCountWanted
