/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.UnmarkedSuffixTree

/-!
# Tests for the unmarked compressed suffix tree

On the input `ab`, written `[0, 1]`: the inclusive interval `[0, 1]` spells the whole input and
interval substrings are cut off at the end; the state `a` is implicit, the state `ab` is a leaf,
and the root-to-`ab` edge has inclusive label `[0, 1]`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.UnmarkedSuffixTreeTests

open Cslib.Algorithms.Lean

/-- The input `ab`, with `a = 0` and `b = 1`. -/
private abbrev T : List ℕ := [0, 1]

/-- The trie state `a`. -/
private def sA : SuffixTrie.State T := ⟨[0], ⟨[], [1], rfl⟩⟩

/-- The trie state `ab`. -/
private def sAB : SuffixTrie.State T := ⟨[0, 1], ⟨[], [], rfl⟩⟩

/-- The inclusive interval `[0, 1]` of `ab` is the whole input. -/
example : SuffixTree.intervalSub T 0 1 = [0, 1] := rfl

/-- The inclusive interval `[1, 1]` is the last symbol. -/
example : SuffixTree.intervalSub T 1 1 = [1] := rfl

/-- An interval with `r + 1 ≤ l` is empty. -/
example : SuffixTree.intervalSub T 1 0 = [] := rfl

/-- An interval running past the end is cut off at the end. -/
example : SuffixTree.intervalSub T 1 5 = [1] := rfl

/-- The only two-symbol substring of `ab` that starts with `a` is `ab`. -/
private theorem snd_eq_one {a : ℕ} (h : [0, a] <:+: T) : a = 1 := by
  obtain ⟨s, t, hst⟩ := h
  have hl := congrArg List.length hst
  simp only [List.length_append, List.length_cons, List.length_nil, T] at hl
  have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hs
  simp [T] at hst
  exact hst.1

/-- The prefixes of `ab`. -/
private theorem prefix_ab {p : List ℕ} (hp : p <+: [0, 1]) : p = [] ∨ p = [0] ∨ p = [0, 1] := by
  obtain ⟨w, hw⟩ := hp
  rcases p with _ | ⟨x, _ | ⟨y, _ | ⟨z, q⟩⟩⟩
  · exact Or.inl rfl
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hw
    exact Or.inr (Or.inl (by rw [hw.1]))
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hw
    exact Or.inr (Or.inr (by rw [hw.1, hw.2.1]))
  · simp at hw

/-- The state `ab` is a leaf: no trie edge leaves it. -/
private theorem sAB_leaf : SuffixTree.IsLeaf T sAB := by
  intro a t ht
  have ht' : t.val = [0, 1, a] := ht
  have hl := t.property.sublist.length_le
  rw [ht'] at hl
  simp [T] at hl

/-- The state `a` is implicit: it is not the root, it has one continuation only, and it is not a
leaf. -/
private theorem sA_implicit : ¬ SuffixTree.IsExplicit T sA := by
  rintro (h | ⟨a, b, hab, ⟨t, ht⟩, ⟨u, hu⟩⟩ | h)
  · have h' := congrArg Subtype.val h
    simp [sA, SuffixTrie.root] at h'
  · have ht' : t.val = [0, a] := ht
    have hu' : u.val = [0, b] := hu
    have ha : a = 1 := snd_eq_one (by rw [← ht']; exact t.property)
    have hb : b = 1 := snd_eq_one (by rw [← hu']; exact u.property)
    exact hab (ha.trans hb.symm)
  · exact h 1 sAB (show sAB.val = sA.val ++ [1] from rfl)

/-- The state `a` is implicit. -/
example : ¬ SuffixTree.IsExplicit T sA := sA_implicit

/-- The state `ab` is a leaf. -/
example : SuffixTree.IsLeaf T sAB := sAB_leaf

/-- The root-to-`ab` edge has inclusive label `[0, 1]`. -/
example : SuffixTree.IsEdge T (SuffixTrie.root T) sAB 0 1 := by
  unfold SuffixTree.IsEdge
  refine ⟨Or.inl rfl, Or.inr (Or.inr sAB_leaf), Nat.zero_le _, by decide, rfl, ?_⟩
  intro p hp h0 h01 u hu
  have hp' : p <+: [0, 1] := hp
  rcases prefix_ab hp' with rfl | rfl | rfl
  · exact (h0 rfl).elim
  · have hu' : u = sA := Subtype.ext hu
    rw [hu']
    exact sA_implicit
  · exact (h01 rfl).elim

end Cslib.Algorithms.Lean.UnmarkedSuffixTreeTests
