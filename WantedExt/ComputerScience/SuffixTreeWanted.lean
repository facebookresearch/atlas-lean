/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.ComputerScience.SuffixTrieWanted
public import Mathlib.Computability.NFA
public import Mathlib.Data.List.Infix

/-!
# Unmarked compressed suffix tree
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

/-- **Unmarked compressed suffix tree.** The ordinary explicit states of `STree(T)` are
the root, the branching trie states with at least two outgoing edges, and the leaves;
every other trie state is an implicit position strictly inside some edge. Each edge is
a maximal nonempty path between consecutive explicit states, labelled by one inclusive
interval of positions in `T`, and is found by its first symbol. No final-state marks are
stored: every suffix ends either at an explicit state or strictly inside an edge.

Suffix links are stored on branching states: dropping the first symbol of a non-root
branching label gives a branching state, since both continuation symbols still occur.
The root has no ordinary tree link; its link and the edges from `⊥` are the auxiliary
suffix-trie convention. Every position has a canonical reference pair (explicit ancestor
plus interval, possibly empty); at an explicit state the remainder is empty.

The input is a list, so it is finite; neither a nonempty input nor a finite alphabet is
required. Source: E. Ukkonen, *On-line construction of suffix trees*, Algorithmica 14
(1995), 249–260, §3, https://doi.org/10.1007/BF01206331. -/
theorem_wanted suffixTree_specification {α : Type*} (T : List α) :
    (∀ s : SuffixTrie.State T, IsExplicit T s ↔
      s = SuffixTrie.root T ∨ IsBranching T s ∨ IsLeaf T s) ∧
    IsExplicit T (SuffixTrie.root T) ∧
    Finite {s : SuffixTrie.State T // IsExplicit T s} ∧
    (∀ s : SuffixTrie.State T, IsBranching T s ↔ ∃ a b : α, a ≠ b ∧
      (∃ t : SuffixTrie.State T, t ∈ (SuffixTrie.automaton T).step s a) ∧
      (∃ t : SuffixTrie.State T, t ∈ (SuffixTrie.automaton T).step s b)) ∧
    (∀ s : SuffixTrie.State T, IsLeaf T s ↔
      ∀ (a : α) (t : SuffixTrie.State T), t ∉ (SuffixTrie.automaton T).step s a) ∧
    (∀ (s t : SuffixTrie.State T) (l r : ℕ), IsEdge T s t l r ↔
      IsExplicit T s ∧ IsExplicit T t ∧ l ≤ r ∧ r < T.length ∧
      t.val = s.val ++ intervalSub T l r ∧
      ∀ p : List α, p <+: intervalSub T l r → p ≠ [] → p ≠ intervalSub T l r →
        ∀ u : SuffixTrie.State T, u.val = s.val ++ p → ¬IsExplicit T u) ∧
    (∀ (s t : SuffixTrie.State T) (l r : ℕ), IsEdge T s t l r →
      intervalSub T l r ≠ []) ∧
    (∀ (s t : SuffixTrie.State T) (l r : ℕ), IsEdge T s t l r → s ≠ t) ∧
    (∀ (s t : SuffixTrie.State T) (l r : ℕ) (p : List α), IsEdge T s t l r →
      p <+: intervalSub T l r → p ≠ [] → p ≠ intervalSub T l r →
      ∃ u : SuffixTrie.State T, u.val = s.val ++ p ∧ ¬IsExplicit T u) ∧
    (∀ u : SuffixTrie.State T, ¬IsExplicit T u →
      ∃ (s t : SuffixTrie.State T) (l r : ℕ) (p : List α), IsEdge T s t l r ∧
        p <+: intervalSub T l r ∧ p ≠ [] ∧ p ≠ intervalSub T l r ∧
        u.val = s.val ++ p) ∧
    (∀ (s t1 t2 : SuffixTrie.State T) (l1 r1 l2 r2 : ℕ) (a : α)
      (w1 w2 : List α), IsEdge T s t1 l1 r1 → IsEdge T s t2 l2 r2 →
      intervalSub T l1 r1 = a :: w1 → intervalSub T l2 r2 = a :: w2 →
      t1 = t2 ∧ intervalSub T l1 r1 = intervalSub T l2 r2) ∧
    (∀ (s u : SuffixTrie.State T) (a : α), IsExplicit T s →
      u ∈ (SuffixTrie.automaton T).step s a →
      ∃ (t : SuffixTrie.State T) (l r : ℕ) (w : List α), IsEdge T s t l r ∧
        intervalSub T l r = a :: w) ∧
    (∀ w : List α, w <:+ T →
      (∃ s : SuffixTrie.State T, IsExplicit T s ∧ s.val = w) ∨
      (∃ (s t : SuffixTrie.State T) (l r : ℕ) (p : List α), IsExplicit T s ∧
        IsEdge T s t l r ∧ p <+: intervalSub T l r ∧ p ≠ [] ∧
        p ≠ intervalSub T l r ∧ s.val ++ p = w)) ∧
    (∀ (s t : SuffixTrie.State T), TreeSuffixLink T s t ↔
      (IsBranching T s ∨ s = SuffixTrie.root T) ∧ IsExplicit T t ∧
      SuffixTrie.SuffixLink T s t) ∧
    (∀ s : SuffixTrie.State T, IsBranching T s → s ≠ SuffixTrie.root T →
      ∃! t : SuffixTrie.State T, TreeSuffixLink T s t) ∧
    (∀ (s t : SuffixTrie.State T), TreeSuffixLink T s t → IsBranching T t) ∧
    (∀ (s : SuffixTrie.State T) (a : α) (x : List α), IsBranching T s →
      s ≠ SuffixTrie.root T → s.val = a :: x →
      ∃ t : SuffixTrie.State T, t.val = x ∧ IsBranching T t) ∧
    (∀ t : SuffixTrie.State T, ¬TreeSuffixLink T (SuffixTrie.root T) t) ∧
    (∀ (s t : SuffixTrie.State T), TreeSuffixLink T s t →
      SuffixTrie.SuffixLink T s t) ∧
    (SuffixTrie.AugmentedLink T (some (SuffixTrie.root T)) none ∧
      ∀ a : α, SuffixTrie.AugmentedArc T none a (some (SuffixTrie.root T))) ∧
    (∀ p : SuffixTrie.State T, ∃ (s : SuffixTrie.State T) (l r : ℕ),
      IsCanonical T s l r p) ∧
    (∀ (s : SuffixTrie.State T) (l r : ℕ) (p : SuffixTrie.State T),
      IsCanonical T s l r p → IsExplicit T p → s = p ∧ intervalSub T l r = []) ∧
    (∀ s : SuffixTrie.State T, IsExplicit T s → IsRefPair T s 1 0 s) ∧
    (∀ (s : SuffixTrie.State T) (l r : ℕ) (p : SuffixTrie.State T),
      IsRefPair T s l r p ↔
      IsExplicit T s ∧ p.val = s.val ++ intervalSub T l r ∧
      (l ≤ r → r < T.length)) ∧
    (∀ (s : SuffixTrie.State T) (l r : ℕ) (p : SuffixTrie.State T),
      IsCanonical T s l r p ↔ IsRefPair T s l r p ∧
      ∀ s' : SuffixTrie.State T, IsExplicit T s' → s.val <+: s'.val →
        s'.val <+: p.val → s'.val.length ≤ s.val.length)

end Cslib.Algorithms.Lean.SuffixTree
