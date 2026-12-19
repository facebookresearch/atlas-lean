/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.IrredundantCommonSubwords
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Compact generalized suffix trees of two strings: definitions

The nodes, path labels and words of a compact generalized suffix tree of two strings `s₁` and
`s₂`, supplied as an array of nodes numbered with parents before children
(`GeneralizedSuffixTree`), and facts about the terminated suffixes that label its leaves.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012), 34, Methods, "Discovery of the irredundant
common subwords", https://doi.org/10.1186/1748-7188-7-34.
-/

@[expose] public section

namespace WantedExt.Biology.IrredundantCommonSubwordsWanted

open Domains.Biology.ComputationalBiology.IrredundantCommonSubwords

/-- A compact tree node. `sample` describes its path by a suffix and a depth;
`leaf` is absent at internal nodes. Suffix offsets and node IDs are zero-based. -/
structure TreeNode where
  parent : ℕ
  depth : ℕ
  sample : Bool × ℕ
  leaf : Option (Bool × ℕ)
  deriving Inhabited

/-- `false` selects the first string, `true` the second. -/
def sourceString {α : Type*} (s₁ s₂ : List α) (c : Bool) : List α :=
  if c then s₂ else s₁

/-- The suffix of the selected string from the zero-based offset `k`, followed by that string's
own terminator; the two strings get distinct terminators. -/
def suffixKey {α : Type*} (s₁ s₂ : List α) (c : Bool) (k : ℕ) : List (Sum α Bool) :=
  ((sourceString s₁ s₂ c).drop k).map Sum.inl ++ [Sum.inr c]

/-- The label of the path from the root to the node: the first `depth` letters of its sample
suffix key. -/
def nodeKey {α : Type*} (s₁ s₂ : List α) (v : TreeNode) : List (Sum α Bool) :=
  (suffixKey s₁ s₂ v.sample.1 v.sample.2).take v.depth

/-- A supplied compact generalized suffix tree, numbered with parents before children.
The conditions describe its edges, branching and exactly one leaf per terminated suffix. -/
def GeneralizedSuffixTree {α : Type*} (s₁ s₂ : List α) (t : Array TreeNode) : Prop :=
  0 < t.size ∧ (t.getD 0 default).parent = 0 ∧ (t.getD 0 default).depth = 0 ∧
  (∀ v, v < t.size →
    let a := t.getD v default
    a.sample.2 ≤ (sourceString s₁ s₂ a.sample.1).length ∧
    (nodeKey s₁ s₂ a).length = a.depth ∧
    (v ≠ 0 → a.parent < v ∧ (t.getD a.parent default).depth < a.depth ∧
      nodeKey s₁ s₂ (t.getD a.parent default) <+: nodeKey s₁ s₂ a) ∧
    (match a.leaf with
      | some (c, k) => k ≤ (sourceString s₁ s₂ c).length ∧
          nodeKey s₁ s₂ a = suffixKey s₁ s₂ c k ∧
          ¬ ∃ u, u < t.size ∧ u ≠ 0 ∧ (t.getD u default).parent = v
      | none => ∃ u z, u < t.size ∧ z < t.size ∧ u ≠ 0 ∧ z ≠ 0 ∧ u ≠ z ∧
          (t.getD u default).parent = v ∧ (t.getD z default).parent = v)) ∧
  (∀ u v, u < t.size → v < t.size → u ≠ 0 → v ≠ 0 → u ≠ v →
    (t.getD u default).parent = (t.getD v default).parent →
    (nodeKey s₁ s₂ (t.getD u default))[(t.getD (t.getD u default).parent default).depth]? ≠
      (nodeKey s₁ s₂ (t.getD v default))[(t.getD (t.getD v default).parent default).depth]?) ∧
  (∀ c k, k ≤ (sourceString s₁ s₂ c).length →
    ∃! v, v < t.size ∧ (t.getD v default).leaf = some (c, k))

/-- Word denoted by a node ID, without either terminator. -/
def nodeWord {α : Type*} (s₁ s₂ : List α) (t : Array TreeNode) (v : ℕ) : List α :=
  let a := t.getD v default
  ((sourceString s₁ s₂ a.sample.1).drop a.sample.2).take a.depth

/-! ### Suffix keys -/

section Keys

variable {α : Type*} {s₁ s₂ : List α}

theorem sourceString_false : sourceString s₁ s₂ false = s₁ := by
  simp [sourceString]

theorem sourceString_true : sourceString s₁ s₂ true = s₂ := by
  simp [sourceString]

theorem length_suffixKey (c : Bool) (k : ℕ) :
    (suffixKey s₁ s₂ c k).length = (sourceString s₁ s₂ c).length - k + 1 := by
  simp [suffixKey]

-- An entry of a list read through a prefix.
theorem getElem?_eq_of_prefix {β : Type*} {l₁ l₂ : List β} (h : l₁ <+: l₂) {i : ℕ}
    (hi : i < l₁.length) : l₂[i]? = l₁[i]? := by
  rw [List.prefix_iff_getElem?.mp h i hi]
  exact (List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩).symm

-- An infix of `s` is a prefix of a suffix of `s`.
theorem exists_prefix_drop_of_infix {β : Type*} {w s : List β} (h : w <:+: s) :
    ∃ k, k ≤ s.length ∧ w <+: s.drop k := by
  obtain ⟨r, hwr, hrs⟩ := List.infix_iff_prefix_suffix.mp h
  refine ⟨s.length - r.length, Nat.sub_le _ _, ?_⟩
  rw [← List.suffix_iff_eq_drop.mp hrs]
  exact hwr

-- The prefixes of a suffix key: the words of letters of the suffix, and the whole key.
theorem prefix_suffixKey_iff {c : Bool} {k : ℕ} {P : List (Sum α Bool)} :
    P <+: suffixKey s₁ s₂ c k ↔
      (∃ w, w <+: (sourceString s₁ s₂ c).drop k ∧ P = w.map Sum.inl) ∨
        P = suffixKey s₁ s₂ c k := by
  constructor
  · intro h
    by_cases hlen : P.length ≤ ((sourceString s₁ s₂ c).drop k).length
    · left
      refine ⟨((sourceString s₁ s₂ c).drop k).take P.length, List.take_prefix _ _, ?_⟩
      calc P = (suffixKey s₁ s₂ c k).take P.length := List.prefix_iff_eq_take.mp h
        _ = _ := by
          rw [suffixKey, List.take_append_of_le_length (by simpa using hlen), List.map_take]
    · right
      have h2 := h.length_le
      rw [length_suffixKey] at h2
      simp only [List.length_drop] at hlen
      calc P = (suffixKey s₁ s₂ c k).take P.length := List.prefix_iff_eq_take.mp h
        _ = suffixKey s₁ s₂ c k := List.take_of_length_le (by rw [length_suffixKey]; omega)
  · rintro (⟨w, hw, rfl⟩ | rfl)
    · exact (hw.map Sum.inl).trans (List.prefix_append _ _)
    · exact List.prefix_rfl

-- A suffix key contains its own terminator.
theorem inr_mem_suffixKey (c : Bool) (k : ℕ) : Sum.inr c ∈ suffixKey s₁ s₂ c k := by
  simp [suffixKey]

-- A word of letters contains no terminator.
theorem inr_not_mem_map_inl (b : Bool) (w : List α) : Sum.inr b ∉ w.map Sum.inl := by
  simp

-- The only terminator in a suffix key is its own.
theorem inr_mem_suffixKey_iff {b c : Bool} {k : ℕ} :
    Sum.inr b ∈ suffixKey s₁ s₂ c k ↔ b = c := by
  unfold suffixKey
  rw [List.mem_append, List.mem_singleton, Sum.inr.injEq]
  exact or_iff_right (inr_not_mem_map_inl b _)

-- A word of letters that is a prefix of a suffix is a prefix of its suffix key.
theorem map_inl_prefix_suffixKey {c : Bool} {k : ℕ} {w : List α}
    (hw : w <+: (sourceString s₁ s₂ c).drop k) : w.map Sum.inl <+: suffixKey s₁ s₂ c k := by
  unfold suffixKey
  exact (hw.map Sum.inl).trans (List.prefix_append _ _)

-- A common prefix of suffix keys of different strings is a word of letters, a prefix of both
-- suffixes.
theorem eq_map_inl_of_prefix_suffixKey {c c' : Bool} {k k' : ℕ} {P : List (Sum α Bool)}
    (hcc : c ≠ c') (h : P <+: suffixKey s₁ s₂ c k) (h' : P <+: suffixKey s₁ s₂ c' k') :
    ∃ w, w <+: (sourceString s₁ s₂ c).drop k ∧ w <+: (sourceString s₁ s₂ c').drop k' ∧
      P = w.map Sum.inl := by
  rcases prefix_suffixKey_iff.mp h with ⟨w, hw, rfl⟩ | rfl
  · rcases prefix_suffixKey_iff.mp h' with ⟨w', hw', hww⟩ | hww
    · have hw' : w = w' := List.map_injective_iff.mpr Sum.inl_injective hww
      subst hw'
      exact ⟨w, hw, hw', rfl⟩
    · exact (inr_not_mem_map_inl c' w (by rw [hww]; exact inr_mem_suffixKey c' k')).elim
  · rcases prefix_suffixKey_iff.mp h' with ⟨w', hw', hww⟩ | hww
    · exact (inr_not_mem_map_inl c w' (by rw [← hww]; exact inr_mem_suffixKey c k)).elim
    · have hmem : Sum.inr c ∈ suffixKey s₁ s₂ c' k' := by
        rw [← hww]
        exact inr_mem_suffixKey c k
      exact absurd (inr_mem_suffixKey_iff.mp hmem) hcc

-- Suffix keys form a prefix-free family: one is a prefix of another only when they are equal.
theorem suffixKey_prefix_suffixKey {c c' : Bool} {k k' : ℕ}
    (hk : k ≤ (sourceString s₁ s₂ c).length) (hk' : k' ≤ (sourceString s₁ s₂ c').length)
    (h : suffixKey s₁ s₂ c k <+: suffixKey s₁ s₂ c' k') : c = c' ∧ k = k' := by
  rcases prefix_suffixKey_iff.mp h with ⟨w, -, hw⟩ | hw
  · exact (inr_not_mem_map_inl c w (by rw [← hw]; exact inr_mem_suffixKey c k)).elim
  · have hc : c = c' := by
      have hlast := congrArg List.getLast? hw
      simpa [suffixKey] using hlast
    subst hc
    have hlen := congrArg List.length hw
    simp only [length_suffixKey] at hlen
    exact ⟨rfl, by omega⟩

-- A node key is a prefix of the node's sample suffix key.
theorem nodeKey_prefix_suffixKey (a : TreeNode) :
    nodeKey s₁ s₂ a <+: suffixKey s₁ s₂ a.sample.1 a.sample.2 :=
  List.take_prefix _ _

-- A node whose key is a word of letters denotes that word.
theorem nodeWord_eq_of_nodeKey_eq {t : Array TreeNode} {v : ℕ} {w : List α}
    (h : nodeKey s₁ s₂ (t.getD v default) = w.map Sum.inl) : nodeWord s₁ s₂ t v = w := by
  change ((sourceString s₁ s₂ (t.getD v default).sample.1).drop
    (t.getD v default).sample.2).take (t.getD v default).depth = w
  unfold nodeKey suffixKey at h
  by_cases hd : (t.getD v default).depth ≤
      ((sourceString s₁ s₂ (t.getD v default).sample.1).drop (t.getD v default).sample.2).length
  · rw [List.take_append_of_le_length (by simpa using hd), ← List.map_take] at h
    exact List.map_injective_iff.mpr Sum.inl_injective h
  · exfalso
    simp only [List.length_drop, not_le] at hd
    rw [List.take_of_length_le (by simp only [List.length_append, List.length_map,
      List.length_drop, List.length_singleton]; omega)] at h
    have hmem : Sum.inr (t.getD v default).sample.1 ∈ w.map Sum.inl := by
      rw [← h]
      simp
    exact inr_not_mem_map_inl _ w hmem

end Keys

end WantedExt.Biology.IrredundantCommonSubwordsWanted
