/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ComputerScience.SuffixTrie
public import Mathlib.Computability.NFA
public import Mathlib.Data.List.Infix

/-!
# Unmarked compressed suffix tree

Definitions over the suffix-trie states for Ukkonen's unmarked compressed suffix tree.
Background: E. Ukkonen, *On-line construction of suffix trees*, Algorithmica 14 (1995),
249–260, https://doi.org/10.1007/BF01206331.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.SuffixTree

/-- Inclusive interval substring `T[l..r]`, that is `T.extract l (r + 1)`: empty when
`r + 1 ≤ l` or `T.length ≤ l`, and cut off at the end of `T` when `T.length ≤ r`. -/
def intervalSub {α : Type*} (T : List α) (l r : ℕ) : List α :=
  T.extract l (r + 1)

/-- A trie state is branching when two distinct symbols continue it in the trie. -/
def IsBranching {α : Type*} (T : List α) (s : SuffixTrie.State T) : Prop :=
  ∃ a b : α, a ≠ b ∧
    (∃ t : SuffixTrie.State T, t ∈ (SuffixTrie.automaton T).step s a) ∧
    (∃ t : SuffixTrie.State T, t ∈ (SuffixTrie.automaton T).step s b)

/-- A trie state is a leaf when it has no outgoing trie edge. -/
def IsLeaf {α : Type*} (T : List α) (s : SuffixTrie.State T) : Prop :=
  ∀ (a : α) (t : SuffixTrie.State T), t ∉ (SuffixTrie.automaton T).step s a

/-- Ordinary explicit states: the root, the branching states, and the leaves. -/
def IsExplicit {α : Type*} (T : List α) (s : SuffixTrie.State T) : Prop :=
  s = SuffixTrie.root T ∨ IsBranching T s ∨ IsLeaf T s

/-- A compressed edge from explicit `s` to explicit `t` labelled by `T[l..r]` with
`l ≤ r < T.length`: a maximal nonempty path, so every strict intermediate prefix lands on an
implicit state. -/
def IsEdge {α : Type*} (T : List α) (s t : SuffixTrie.State T) (l r : ℕ) : Prop :=
  IsExplicit T s ∧ IsExplicit T t ∧ l ≤ r ∧ r < T.length ∧
    t.val = s.val ++ intervalSub T l r ∧
    ∀ p : List α, p <+: intervalSub T l r → p ≠ [] → p ≠ intervalSub T l r →
      ∀ u : SuffixTrie.State T, u.val = s.val ++ p → ¬IsExplicit T u

/-- Ordinary tree suffix links: trie suffix links from branching states (or the root)
to explicit states. -/
def TreeSuffixLink {α : Type*} (T : List α) (s t : SuffixTrie.State T) : Prop :=
  (IsBranching T s ∨ s = SuffixTrie.root T) ∧ IsExplicit T t ∧
    SuffixTrie.SuffixLink T s t

/-- A reference pair for `p`: an explicit ancestor `s` and an interval spelling the
remaining path, allowing an empty interval; a nonempty interval has `r < T.length`. -/
def IsRefPair {α : Type*} (T : List α) (s : SuffixTrie.State T) (l r : ℕ)
    (p : SuffixTrie.State T) : Prop :=
  IsExplicit T s ∧ p.val = s.val ++ intervalSub T l r ∧ (l ≤ r → r < T.length)

/-- A canonical reference pair: the ancestor is the closest explicit ancestor,
i.e. the longest explicit prefix of the position. -/
def IsCanonical {α : Type*} (T : List α) (s : SuffixTrie.State T) (l r : ℕ)
    (p : SuffixTrie.State T) : Prop :=
  IsRefPair T s l r p ∧
    ∀ s' : SuffixTrie.State T, IsExplicit T s' → s.val <+: s'.val → s'.val <+: p.val →
      s'.val.length ≤ s.val.length

end Cslib.Algorithms.Lean.SuffixTree
