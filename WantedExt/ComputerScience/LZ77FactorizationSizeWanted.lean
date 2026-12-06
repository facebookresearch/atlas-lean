/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.StringMatching.Basic

/-!
# Size of the greedy LZ77 factorization

Earlier occurrences are matched against the entire text, allowing overlap.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.LZ77

/-- A phrase has an occurrence whose zero-based start is strictly earlier than `start`.
The source need not end before `start` or begin at a phrase boundary. -/
def EarlierOccurrence {α : Type*} (text phrase : List α) (start : ℕ) : Prop :=
  ∃ source : ℕ, source < start ∧ StringMatching.MatchAt phrase text source

/-- A factorization into nonempty phrases, each a singleton or a copy from an earlier start. -/
def IsFactorization {α : Type*} (text : List α) (phrases : List (List α)) : Prop :=
  phrases.flatten = text ∧
    ∀ i : Fin phrases.length,
      phrases[i] ≠ [] ∧
        (phrases[i].length = 1 ∨
          EarlierOccurrence text phrases[i] (phrases.take i.val).flatten.length)

/-- At each phrase start, take a longest prefix with an earlier occurrence; take a single
symbol precisely when no nonempty prefix has an earlier occurrence. -/
def IsGreedyFactorization {α : Type*} (text : List α) (phrases : List (List α)) : Prop :=
  IsFactorization text phrases ∧
    ∀ i : Fin phrases.length,
      let start := (phrases.take i.val).flatten.length
      let phrase := phrases[i]
      (EarlierOccurrence text phrase start ∧
        ∀ candidate : List α, StringMatching.MatchAt candidate text start →
          EarlierOccurrence text candidate start → candidate.length ≤ phrase.length) ∨
      (phrase.length = 1 ∧
        ∀ candidate : List α, StringMatching.MatchAt candidate text start →
          candidate ≠ [] → ¬EarlierOccurrence text candidate start)

/-- **Size of the greedy LZ77 factorization.** Every finite text has a greedy factorization.
Its number of phrases, denoted `z(T)`, is the same for every greedy factorization and is
at most the number of phrases in every factorization into single symbols or phrases with
earlier occurrences. Starts are zero-based, and source occurrences may overlap their phrases.
The empty text is included; no finiteness assumption on the alphabet is needed.

Sources: Abraham Lempel and Jacob Ziv, "On the Complexity of Finite Sequences",
IEEE Transactions on Information Theory 22(1) (1976); Dominik Kempa and Nicola Prezza,
"At the Roots of Dictionary Compression: String Attractors", STOC (2018),
arXiv:1710.10964. The overlap-permitted convention here is that of the ATLAS page
"Size z of the greedy LZ77 factorization"; Kempa and Prezza use nonoverlapping sources. -/
theorem_wanted exists_greedyFactorization_size_minimal {α : Type*} (text : List α) :
    ∃ z : ℕ,
      (∃ phrases : List (List α), IsGreedyFactorization text phrases) ∧
      (∀ phrases : List (List α), IsGreedyFactorization text phrases → phrases.length = z) ∧
      (∀ phrases : List (List α), IsFactorization text phrases → z ≤ phrases.length)

end Cslib.Algorithms.Lean.LZ77
