/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Computability.MyhillNerode
public import Mathlib.Computability.NFA
public import Mathlib.Data.List.Infix
public import Mathlib.Logic.Relation
public import WantedExt.ComputerScience.SuffixTrieWanted

@[expose] public section

namespace Cslib.Algorithms.Lean.SuffixTrie

/-- An ordinary state is essential when its label is a prefix of the input, or when at
least two ordinary suffix links point to it. -/
def IsEssential {α : Type*} (T : List α) (s : State T) : Prop :=
  s.val <+: T ∨ ∃ p q : State T, p ≠ q ∧ SuffixLink T p s ∧ SuffixLink T q s

/-- The right language of an ordinary state: the continuations accepted from it. -/
def rightLanguage {α : Type*} (T : List α) (s : State T) : Language α :=
  (automaton T).acceptsFrom {s}

/-- **Right-language equivalence in a suffix trie.** Two ordinary states of the suffix trie
of `T` have the same right language (the same set of accepted continuations) exactly when
one occurs on the other's suffix-link path and no state after the starting state on the
subpath between them is essential. A state is equivalent to itself by the length-zero
subpath. Only ordinary states are considered; the auxiliary state plays no role.
Identifying ordinary states with equal right languages yields the states of the minimal
suffix automaton with nonempty right language: each right language is the left quotient of
the accepted suffix language by the state's label, and the range of `rightLanguage` is
exactly the set of nonempty left quotients. These are the states of Mathlib's
`Language.toDFA` minimal DFA; the empty quotient is the optional rejecting sink added when
a total transition function is required.

The input is a list, so it is finite; neither a nonempty input nor a finite alphabet is
required. Source: E. Ukkonen, *On-line construction of suffix trees*, Algorithmica 14
(1995), 249–260, §5, Theorem 3, https://doi.org/10.1007/BF01206331. -/
theorem_wanted suffixTrie_rightLanguageEquiv {α : Type*} (T : List α) (s t : State T) :
    (rightLanguage T s = rightLanguage T t ↔
      Relation.ReflTransGen (fun a b : State T => SuffixLink T a b ∧ ¬ IsEssential T b) s t ∨
        Relation.ReflTransGen (fun a b : State T => SuffixLink T a b ∧ ¬ IsEssential T b) t s) ∧
    (∀ u : State T, rightLanguage T u = (automaton T).accepts.leftQuotient u.val) ∧
    Set.range (rightLanguage T) =
      {q | q ∈ Set.range (automaton T).accepts.leftQuotient ∧ q ≠ 0}

end Cslib.Algorithms.Lean.SuffixTrie
