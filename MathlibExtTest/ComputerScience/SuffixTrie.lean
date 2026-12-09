/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ComputerScience.SuffixTrie

/-!
# Tests for the suffix trie specification

On the input `[0, 1, 0]`, whose suffixes overlap (`[0]` is a proper prefix of the whole
input), the accepted words are exactly the suffixes, evaluation spells the reached
state's label, suffix links delete the head symbol, and the auxiliary state is linked
from the root with arcs back to the root.

Source: E. Ukkonen, *On-line construction of suffix trees*, Algorithmica 14
(1995), 249–260, §2, https://doi.org/10.1007/BF01206331.
-/

namespace MathlibExtTest.ComputerScience.SuffixTrie

open Cslib.Algorithms.Lean.SuffixTrie

/-- Test input with overlapping suffixes. -/
private def T : List ℕ := [0, 1, 0]

/-- Finiteness of the test input's states. -/
private theorem specFinite : Finite (State T) :=
  (suffixTrie_specification T).1

/-- Unique state per substring, for the test input. -/
private theorem specUnique (x : List ℕ) : (∃! s : State T, s.val = x) ↔ x <:+: T :=
  (suffixTrie_specification T).2.1 x

/-- Trie edge existence, for the test input. -/
private theorem specStepExists (s : State T) (a : ℕ) :
    (∃ t : State T, t ∈ (automaton T).step s a) ↔ s.val ++ [a] <:+: T :=
  (suffixTrie_specification T).2.2.2.2.2.1 s a

/-- Evaluation spells the reached label, for the test input. -/
private theorem specEval (w : List ℕ) (s : State T) :
    s ∈ (automaton T).eval w ↔ s.val = w :=
  (suffixTrie_specification T).2.2.2.2.2.2.2.2.1 w s

/-- Acceptance means being a suffix, for the test input. -/
private theorem specAccepts (w : List ℕ) : w ∈ (automaton T).accepts ↔ w <:+ T :=
  (suffixTrie_specification T).2.2.2.2.2.2.2.2.2.1 w

/-- Proper-prefix suffixes end mid-trie, for the test input. -/
private theorem specProper (x y : List ℕ) : x <:+ T → y <:+ T → x <+: y → x ≠ y →
    ∃ s : State T, s.val = x ∧ s ∈ (automaton T).accept ∧
      ∃ (a : ℕ) (t : State T), t ∈ (automaton T).step s a :=
  (suffixTrie_specification T).2.2.2.2.2.2.2.2.2.2.1 x y

/-- Suffix links delete the head symbol, for the test input. -/
private theorem specCons (s : State T) (a : ℕ) (x : List ℕ) : s.val = a :: x →
    ∃ t : State T, SuffixLink T s t ∧ t.val = x :=
  (suffixTrie_specification T).2.2.2.2.2.2.2.2.2.2.2.1 s a x

/-- The root has no ordinary link, for the test input. -/
private theorem specNoRootLink (s : State T) : ¬SuffixLink T (root T) s :=
  (suffixTrie_specification T).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s

/-- The root links to the auxiliary state, for the test input. -/
private theorem specAugRoot (s : State T) :
    AugmentedLink T (some s) none ↔ s = root T :=
  (suffixTrie_specification T).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s

/-- The auxiliary arcs return to the root, for the test input. -/
private theorem specAuxArc (a : ℕ) (t : State T) :
    AugmentedArc T none a (some t) ↔ t = root T :=
  (suffixTrie_specification T).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a t

/-- `[0]` is a suffix of the test input. -/
private theorem h0_suf : ([0] : List ℕ) <:+ T := ⟨[0, 1], rfl⟩

/-- The test input is a suffix of itself. -/
private theorem hT_suf : T <:+ T := ⟨[], rfl⟩

/-- `[1, 0]` is a suffix of the test input. -/
private theorem h10_suf : ([1, 0] : List ℕ) <:+ T := ⟨[0], rfl⟩

/-- `[0]` is a proper prefix of the test input. -/
private theorem h0_pre : ([0] : List ℕ) <+: T := ⟨[1, 0], rfl⟩

/-- `[0, 1]` is a substring of the test input. -/
private theorem h01_sub : ([0, 1] : List ℕ) <:+: T := ⟨[], [0], rfl⟩

/-- A suffix of the test input is accepted. -/
private theorem suffix_accepted : ([0] : List ℕ) ∈ (automaton T).accepts :=
  (specAccepts [0]).mpr h0_suf

/-- A non-suffix of the test input is rejected. -/
private theorem nonsuffix_rejected : ([1, 1] : List ℕ) ∉ (automaton T).accepts := by
  rw [specAccepts]
  decide

/-- The internal suffix `[0]` is accepting and has an outgoing trie edge. -/
private theorem proper_prefix_internal :
    ∃ s : State T, s.val = [0] ∧ s ∈ (automaton T).accept ∧
      ∃ (a : ℕ) (t : State T), t ∈ (automaton T).step s a :=
  specProper [0] T h0_suf hT_suf h0_pre (by decide)

/-- Evaluation on `[0, 1]` reaches exactly the state labelled `[0, 1]`. -/
private theorem eval_reaches :
    (⟨[0, 1], h01_sub⟩ : State T) ∈ (automaton T).eval [0, 1] :=
  (specEval [0, 1] _).mpr rfl

/-- The suffix link of `[1, 0]` deletes the head symbol. -/
private theorem link_deletes_head :
    ∃ t : State T, SuffixLink T ⟨[1, 0], h10_suf.isInfix⟩ t ∧ t.val = [0] :=
  specCons _ 1 [0] rfl

/-- The root has no ordinary suffix link. -/
private theorem root_no_link : ¬SuffixLink T (root T) (root T) :=
  specNoRootLink _

/-- The root links to the auxiliary state. -/
private theorem root_aug_link : AugmentedLink T (some (root T)) none :=
  (specAugRoot _).mpr rfl

/-- The auxiliary state has an arc back to the root. -/
private theorem aux_arc : AugmentedArc T none 0 (some (root T)) :=
  (specAuxArc _ _).mpr rfl

/-- The state `[0]` extends along `1` since `[0, 1]` is a substring. -/
private theorem step_exists :
    ∃ t : State T, t ∈ (automaton T).step ⟨[0], h0_suf.isInfix⟩ 1 :=
  (specStepExists _ _).mpr h01_sub

/-- There is a unique state labelled `[0]`. -/
private theorem unique_state : ∃! s : State T, s.val = [0] :=
  (specUnique [0]).mpr h0_suf.isInfix

/-- The test input has finitely many states. -/
private theorem finite_states : Finite (State T) :=
  specFinite

end MathlibExtTest.ComputerScience.SuffixTrie
