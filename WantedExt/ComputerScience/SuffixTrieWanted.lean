/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Computability.NFA
public import Mathlib.Data.List.Infix
public import Mathlib.Logic.Relation

/-!
# Suffix trie states, acceptance and suffix links
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.SuffixTrie

/-- An ordinary state is a distinct contiguous substring of the input. -/
def State {α : Type*} (T : List α) := {x : List α // x <:+: T}

/-- The root is labelled by the empty string. -/
def root {α : Type*} (T : List α) : State T := ⟨[], List.nil_infix⟩

/-- Trie edges append one symbol; accepting states are suffixes of the input. -/
def automaton {α : Type*} (T : List α) : NFA α (State T) where
  step s a := {t | t.val = s.val ++ [a]}
  start := {root T}
  accept := {s | s.val <:+ T}

/-- An ordinary suffix link deletes the first symbol. The root has no ordinary link. -/
def SuffixLink {α : Type*} (T : List α) (s t : State T) : Prop :=
  ∃ a : α, s.val = a :: t.val

/-- The augmented suffix links also link the root to the auxiliary state `none`. -/
def AugmentedLink {α : Type*} (T : List α) : Option (State T) → Option (State T) → Prop
  | some s, some t => SuffixLink T s t
  | some s, none => s = root T
  | none, _ => False

/-- Augmented arcs include the auxiliary state's arcs to the root for every symbol. -/
def AugmentedArc {α : Type*} (T : List α) :
    Option (State T) → α → Option (State T) → Prop
  | some s, a, some t => t ∈ (automaton T).step s a
  | none, _, some t => t = root T
  | _, _, none => False

/-- **Suffix trie.** Every finite string has one ordinary state for each distinct contiguous
substring, including the empty root. An edge labelled `a` extends `x` to `x ++ [a]` exactly
when the extension is a substring. Accepting states are precisely suffixes, including the
root, and trie paths accepted from the root spell precisely the suffixes. If a suffix is a
proper prefix of another suffix, its accepting state has an outgoing trie edge.

Ordinary suffix links delete the first symbol: `a :: x` links to `x`. Every non-root state
has a unique link, decreasing label length by one, and all ordinary states reach the root
by these links. The auxiliary state is `none`, distinct from every ordinary state `some s`;
the root links to it, and it has an arc to the root for each alphabet symbol. Its arcs
are separate from the ordinary trie transitions used for acceptance.

The input is a list, so it is finite; neither a nonempty input nor a finite alphabet is
required. Source: E. Ukkonen, *On-line construction of suffix trees*, Algorithmica 14
(1995), 249–260, §2, https://doi.org/10.1007/BF01206331. -/
theorem_wanted suffixTrie_specification {α : Type*} (T : List α) :
    Finite (State T) ∧
    (∀ x : List α, (∃! s : State T, s.val = x) ↔ x <:+: T) ∧
    (root T).val = [] ∧
    (automaton T).start = {root T} ∧
    (∀ (s t : State T) (a : α),
      t ∈ (automaton T).step s a ↔ t.val = s.val ++ [a]) ∧
    (∀ (s : State T) (a : α),
      (∃ t : State T, t ∈ (automaton T).step s a) ↔ s.val ++ [a] <:+: T) ∧
    (∀ s : State T, s ∈ (automaton T).accept ↔ s.val <:+ T) ∧
    root T ∈ (automaton T).accept ∧
    (∀ (w : List α) (s : State T),
      s ∈ (automaton T).eval w ↔ s.val = w) ∧
    (∀ w : List α, w ∈ (automaton T).accepts ↔ w <:+ T) ∧
    (∀ x y : List α, x <:+ T → y <:+ T → x <+: y → x ≠ y →
      ∃ s : State T, s.val = x ∧ s ∈ (automaton T).accept ∧
        ∃ (a : α) (t : State T), t ∈ (automaton T).step s a) ∧
    (∀ (s : State T) (a : α) (x : List α), s.val = a :: x →
      ∃ t : State T, SuffixLink T s t ∧ t.val = x) ∧
    (∀ s : State T, s ≠ root T → ∃! t : State T, SuffixLink T s t) ∧
    (∀ s t : State T, SuffixLink T s t → t.val.length + 1 = s.val.length) ∧
    (∀ s : State T, ¬SuffixLink T (root T) s) ∧
    (∀ s : State T, Relation.ReflTransGen (SuffixLink T) s (root T)) ∧
    (∀ s : State T, (some s : Option (State T)) ≠ none) ∧
    (∀ s t : State T, AugmentedLink T (some s) (some t) ↔ SuffixLink T s t) ∧
    (∀ s : State T, AugmentedLink T (some s) none ↔ s = root T) ∧
    (∀ q : Option (State T), ¬AugmentedLink T none q) ∧
    (∀ (s t : State T) (a : α),
      AugmentedArc T (some s) a (some t) ↔ t ∈ (automaton T).step s a) ∧
    (∀ (a : α) (t : State T), AugmentedArc T none a (some t) ↔ t = root T) ∧
    (∀ (q : Option (State T)) (a : α), ¬AugmentedArc T q a none)

end Cslib.Algorithms.Lean.SuffixTrie
