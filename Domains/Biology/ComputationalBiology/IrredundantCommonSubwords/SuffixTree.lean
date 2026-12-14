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

/-! # Compact generalized suffix trees of two strings

A compact generalized suffix tree of two strings `s₁` and `s₂` is supplied as an array of nodes,
numbered with parents before children (`GeneralizedSuffixTree`). In such a tree a node is an
ancestor of another exactly when its path label is a prefix of the other's, distinct nodes have
distinct path labels, and the tree has at most `2 * (|s₁| + |s₂|) + 3` nodes. The deepest node on
the path from the leaf of the suffix of `s₁` at position `k` that has leaves of both strings below
it is labelled by the longest prefix of that suffix occurring in `s₂`, of length the matching
statistic `l_{s₁}(k)`; symmetrically for the suffixes of `s₂`.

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
    · have hlast := congrArg List.getLast? hww
      simp [suffixKey] at hlast
      exact absurd hlast hcc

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
  show ((sourceString s₁ s₂ (t.getD v default).sample.1).drop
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

/-! ### Ancestors in a compact generalized suffix tree -/

section Tree

variable {α : Type*} {s₁ s₂ : List α} {t : Array TreeNode}

-- The ancestors of a node: the nodes reached by following parent links, the node included.
def IsAncestor (t : Array TreeNode) (x y : ℕ) : Prop :=
  ∃ j : ℕ, (fun u => (t.getD u default).parent)^[j] y = x

theorem IsAncestor.refl (t : Array TreeNode) (y : ℕ) : IsAncestor t y y := ⟨0, rfl⟩

theorem IsAncestor.parent (t : Array TreeNode) (y : ℕ) :
    IsAncestor t (t.getD y default).parent y := ⟨1, rfl⟩

theorem IsAncestor.of_parent {x y : ℕ} (h : IsAncestor t x (t.getD y default).parent) :
    IsAncestor t x y := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j + 1, hj⟩

theorem IsAncestor.trans {x y z : ℕ} (hxy : IsAncestor t x y) (hyz : IsAncestor t y z) :
    IsAncestor t x z := by
  obtain ⟨i, hi⟩ := hxy
  obtain ⟨j, hj⟩ := hyz
  exact ⟨i + j, by rw [Function.iterate_add_apply, hj, hi]⟩

theorem GeneralizedSuffixTree.size_pos (hT : GeneralizedSuffixTree s₁ s₂ t) : 0 < t.size :=
  hT.1

theorem GeneralizedSuffixTree.root_parent (hT : GeneralizedSuffixTree s₁ s₂ t) :
    (t.getD 0 default).parent = 0 :=
  hT.2.1

theorem GeneralizedSuffixTree.root_depth (hT : GeneralizedSuffixTree s₁ s₂ t) :
    (t.getD 0 default).depth = 0 :=
  hT.2.2.1

theorem GeneralizedSuffixTree.sample_le (hT : GeneralizedSuffixTree s₁ s₂ t) {v : ℕ}
    (hv : v < t.size) :
    (t.getD v default).sample.2 ≤ (sourceString s₁ s₂ (t.getD v default).sample.1).length :=
  (hT.2.2.2.1 v hv).1

theorem GeneralizedSuffixTree.length_nodeKey (hT : GeneralizedSuffixTree s₁ s₂ t) {v : ℕ}
    (hv : v < t.size) : (nodeKey s₁ s₂ (t.getD v default)).length = (t.getD v default).depth :=
  (hT.2.2.2.1 v hv).2.1

theorem GeneralizedSuffixTree.parent_spec (hT : GeneralizedSuffixTree s₁ s₂ t) {v : ℕ}
    (hv : v < t.size) (h0 : v ≠ 0) :
    (t.getD v default).parent < v ∧
      (t.getD (t.getD v default).parent default).depth < (t.getD v default).depth ∧
      nodeKey s₁ s₂ (t.getD (t.getD v default).parent default) <+:
        nodeKey s₁ s₂ (t.getD v default) :=
  (hT.2.2.2.1 v hv).2.2.1 h0

theorem GeneralizedSuffixTree.leaf_spec (hT : GeneralizedSuffixTree s₁ s₂ t) {v : ℕ}
    {c : Bool} {k : ℕ} (hv : v < t.size) (hl : (t.getD v default).leaf = some (c, k)) :
    k ≤ (sourceString s₁ s₂ c).length ∧ nodeKey s₁ s₂ (t.getD v default) = suffixKey s₁ s₂ c k ∧
      ¬ ∃ u, u < t.size ∧ u ≠ 0 ∧ (t.getD u default).parent = v := by
  have h := (hT.2.2.2.1 v hv).2.2.2
  rw [hl] at h
  exact h

theorem GeneralizedSuffixTree.internal_spec (hT : GeneralizedSuffixTree s₁ s₂ t) {v : ℕ}
    (hv : v < t.size) (hl : (t.getD v default).leaf = none) :
    ∃ u z, u < t.size ∧ z < t.size ∧ u ≠ 0 ∧ z ≠ 0 ∧ u ≠ z ∧
      (t.getD u default).parent = v ∧ (t.getD z default).parent = v := by
  have h := (hT.2.2.2.1 v hv).2.2.2
  rw [hl] at h
  exact h

theorem GeneralizedSuffixTree.sibling_spec (hT : GeneralizedSuffixTree s₁ s₂ t) {u v : ℕ}
    (hu : u < t.size) (hv : v < t.size) (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv : u ≠ v)
    (hp : (t.getD u default).parent = (t.getD v default).parent) :
    (nodeKey s₁ s₂ (t.getD u default))[(t.getD (t.getD u default).parent default).depth]? ≠
      (nodeKey s₁ s₂ (t.getD v default))[(t.getD (t.getD v default).parent default).depth]? :=
  hT.2.2.2.2.1 u v hu hv hu0 hv0 huv hp

theorem GeneralizedSuffixTree.existsUnique_leaf (hT : GeneralizedSuffixTree s₁ s₂ t) {c : Bool}
    {k : ℕ} (hk : k ≤ (sourceString s₁ s₂ c).length) :
    ∃! v, v < t.size ∧ (t.getD v default).leaf = some (c, k) :=
  hT.2.2.2.2.2 c k hk

theorem GeneralizedSuffixTree.parent_lt_size (hT : GeneralizedSuffixTree s₁ s₂ t) {v : ℕ}
    (hv : v < t.size) : (t.getD v default).parent < t.size := by
  by_cases h0 : v = 0
  · subst h0
    rw [hT.root_parent]
    exact hT.size_pos
  · exact lt_trans (hT.parent_spec hv h0).1 hv

theorem GeneralizedSuffixTree.iterate_lt_size (hT : GeneralizedSuffixTree s₁ s₂ t) {y : ℕ}
    (hy : y < t.size) (j : ℕ) : (fun u => (t.getD u default).parent)^[j] y < t.size := by
  induction j with
  | zero => exact hy
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact hT.parent_lt_size ih

theorem GeneralizedSuffixTree.iterate_le (hT : GeneralizedSuffixTree s₁ s₂ t) {y : ℕ}
    (hy : y < t.size) (j : ℕ) : (fun u => (t.getD u default).parent)^[j] y ≤ y - j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hlt := hT.iterate_lt_size hy j
    generalize (fun u => (t.getD u default).parent)^[j] y = z at ih hlt ⊢
    show (t.getD z default).parent ≤ y - (j + 1)
    by_cases h0 : z = 0
    · subst h0
      rw [hT.root_parent]
      exact Nat.zero_le _
    · have := (hT.parent_spec hlt h0).1
      omega

theorem GeneralizedSuffixTree.isAncestor_zero (hT : GeneralizedSuffixTree s₁ s₂ t) {y : ℕ}
    (hy : y < t.size) : IsAncestor t 0 y :=
  ⟨y, by have := hT.iterate_le hy y; omega⟩

theorem GeneralizedSuffixTree.isAncestor_le (hT : GeneralizedSuffixTree s₁ s₂ t) {x y : ℕ}
    (hy : y < t.size) (h : IsAncestor t x y) : x ≤ y := by
  obtain ⟨j, rfl⟩ := h
  have := hT.iterate_le hy j
  omega

theorem GeneralizedSuffixTree.isAncestor_lt_size (hT : GeneralizedSuffixTree s₁ s₂ t)
    {x y : ℕ} (hy : y < t.size) (h : IsAncestor t x y) : x < t.size := by
  obtain ⟨j, rfl⟩ := h
  exact hT.iterate_lt_size hy j

theorem GeneralizedSuffixTree.nodeKey_prefix_of_isAncestor (hT : GeneralizedSuffixTree s₁ s₂ t)
    {x y : ℕ} (hy : y < t.size) (h : IsAncestor t x y) :
    nodeKey s₁ s₂ (t.getD x default) <+: nodeKey s₁ s₂ (t.getD y default) := by
  obtain ⟨j, rfl⟩ := h
  induction j generalizing y with
  | zero => exact List.prefix_rfl
  | succ j ih =>
    refine (ih (y := (t.getD y default).parent) (hT.parent_lt_size hy)).trans ?_
    by_cases h0 : y = 0
    · subst h0
      simp only [hT.root_parent, List.prefix_rfl]
    · exact (hT.parent_spec hy h0).2.2

theorem GeneralizedSuffixTree.depth_le_of_isAncestor (hT : GeneralizedSuffixTree s₁ s₂ t)
    {x y : ℕ} (hy : y < t.size) (h : IsAncestor t x y) :
    (t.getD x default).depth ≤ (t.getD y default).depth := by
  have h1 := (hT.nodeKey_prefix_of_isAncestor hy h).length_le
  rwa [hT.length_nodeKey (hT.isAncestor_lt_size hy h), hT.length_nodeKey hy] at h1

theorem GeneralizedSuffixTree.isAncestor_parent_of_ne (hT : GeneralizedSuffixTree s₁ s₂ t)
    {x y : ℕ} (h : IsAncestor t x y) (hxy : x ≠ y) :
    y ≠ 0 ∧ IsAncestor t x (t.getD y default).parent := by
  obtain ⟨j, rfl⟩ := h
  cases j with
  | zero => exact absurd rfl hxy
  | succ j =>
    refine ⟨?_, ⟨j, rfl⟩⟩
    rintro rfl
    exact hxy (Function.iterate_fixed (f := fun u => (t.getD u default).parent)
      hT.root_parent (j + 1))

-- The child of a proper ancestor `p` of `y` on the path to `y`.
theorem GeneralizedSuffixTree.exists_child (hT : GeneralizedSuffixTree s₁ s₂ t) {p y : ℕ}
    (hy : y < t.size) (h : IsAncestor t p y) (hpy : p ≠ y) :
    ∃ c, c < t.size ∧ c ≠ 0 ∧ (t.getD c default).parent = p ∧ IsAncestor t c y := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    obtain ⟨hy0, hp⟩ := hT.isAncestor_parent_of_ne h hpy
    by_cases hq : (t.getD y default).parent = p
    · exact ⟨y, hy, hy0, hq, IsAncestor.refl t y⟩
    · obtain ⟨c, hc, hc0, hcp, hcy⟩ :=
        ih _ (hT.parent_spec hy hy0).1 (hT.parent_lt_size hy) hp (Ne.symm hq)
      exact ⟨c, hc, hc0, hcp, IsAncestor.of_parent hcy⟩

-- A node is an ancestor of another exactly when its key is a prefix of the other's.
theorem GeneralizedSuffixTree.isAncestor_of_prefix (hT : GeneralizedSuffixTree s₁ s₂ t)
    {x y : ℕ} (hx : x < t.size) (hy : y < t.size)
    (h : nodeKey s₁ s₂ (t.getD x default) <+: nodeKey s₁ s₂ (t.getD y default)) :
    IsAncestor t x y := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases hx0 : x = 0
    · subst hx0
      exact hT.isAncestor_zero hy
    obtain ⟨hpx, hdp, hkp⟩ := hT.parent_spec hx hx0
    have hpy : IsAncestor t (t.getD x default).parent y :=
      ih _ hpx (hT.parent_lt_size hx) (hkp.trans h)
    by_cases hpy' : (t.getD x default).parent = y
    · exfalso
      have h1 := h.length_le
      rw [hT.length_nodeKey hx, hT.length_nodeKey hy, ← hpy'] at h1
      omega
    obtain ⟨c, hc, hc0, hcp, hcy⟩ := hT.exists_child hy hpy hpy'
    by_cases hcx : c = x
    · rw [← hcx]
      exact hcy
    exfalso
    have hsib := hT.sibling_spec hc hx hc0 hx0 hcx hcp
    have hdc := (hT.parent_spec hc hc0).2.1
    rw [hcp] at hsib hdc
    have e1 := getElem?_eq_of_prefix (hT.nodeKey_prefix_of_isAncestor hy hcy)
      (i := (t.getD (t.getD x default).parent default).depth)
      (by rw [hT.length_nodeKey hc]; exact hdc)
    have e2 := getElem?_eq_of_prefix h
      (i := (t.getD (t.getD x default).parent default).depth)
      (by rw [hT.length_nodeKey hx]; exact hdp)
    exact hsib (e1.symm.trans e2)

theorem GeneralizedSuffixTree.eq_of_nodeKey_eq (hT : GeneralizedSuffixTree s₁ s₂ t) {x y : ℕ}
    (hx : x < t.size) (hy : y < t.size)
    (h : nodeKey s₁ s₂ (t.getD x default) = nodeKey s₁ s₂ (t.getD y default)) : x = y :=
  le_antisymm (hT.isAncestor_le hy (hT.isAncestor_of_prefix hx hy (by simp [h])))
    (hT.isAncestor_le hx (hT.isAncestor_of_prefix hy hx (by simp [h])))

-- A leaf has no descendant other than itself.
theorem GeneralizedSuffixTree.eq_of_isAncestor_leaf (hT : GeneralizedSuffixTree s₁ s₂ t)
    {x y : ℕ} {c : Bool} {k : ℕ} (hx : x < t.size) (hy : y < t.size)
    (hl : (t.getD x default).leaf = some (c, k)) (h : IsAncestor t x y) : y = x := by
  by_contra hne
  obtain ⟨u, hu, hu0, hup, -⟩ := hT.exists_child hy h (Ne.symm hne)
  exact (hT.leaf_spec hx hl).2.2 ⟨u, hu, hu0, hup⟩

/-! ### Leaves -/

open Classical in
-- The node carrying the leaf of the suffix at position `k` of the string selected by `c`.
noncomputable def leafNode (t : Array TreeNode) (c : Bool) (k : ℕ) : ℕ :=
  if h : ∃ v, v < t.size ∧ (t.getD v default).leaf = some (c, k) then Nat.find h else 0

theorem GeneralizedSuffixTree.leafNode_spec (hT : GeneralizedSuffixTree s₁ s₂ t) {c : Bool}
    {k : ℕ} (hk : k ≤ (sourceString s₁ s₂ c).length) :
    leafNode t c k < t.size ∧ (t.getD (leafNode t c k) default).leaf = some (c, k) := by
  have h : ∃ v, v < t.size ∧ (t.getD v default).leaf = some (c, k) :=
    (hT.existsUnique_leaf hk).exists
  rw [leafNode, dif_pos h]
  exact Nat.find_spec h

theorem GeneralizedSuffixTree.eq_leafNode (hT : GeneralizedSuffixTree s₁ s₂ t) {v : ℕ}
    {c : Bool} {k : ℕ} (hv : v < t.size) (hl : (t.getD v default).leaf = some (c, k)) :
    v = leafNode t c k := by
  have hk := (hT.leaf_spec hv hl).1
  obtain ⟨w, -, hw⟩ := hT.existsUnique_leaf hk
  rw [hw v ⟨hv, hl⟩, hw (leafNode t c k) (hT.leafNode_spec hk)]

theorem GeneralizedSuffixTree.nodeKey_leafNode (hT : GeneralizedSuffixTree s₁ s₂ t) {c : Bool}
    {k : ℕ} (hk : k ≤ (sourceString s₁ s₂ c).length) :
    nodeKey s₁ s₂ (t.getD (leafNode t c k) default) = suffixKey s₁ s₂ c k :=
  (hT.leaf_spec (hT.leafNode_spec hk).1 (hT.leafNode_spec hk).2).2.1

/-! ### Colours -/

-- The subtree of node `u` has a leaf of a suffix of the string selected by `b`.
def HasColour (t : Array TreeNode) (b : Bool) (u : ℕ) : Prop :=
  ∃ w, w < t.size ∧ IsAncestor t u w ∧ ∃ k, (t.getD w default).leaf = some (b, k)

-- The subtree of node `u` has leaves of suffixes of both strings.
def IsMixed (t : Array TreeNode) (u : ℕ) : Prop :=
  HasColour t false u ∧ HasColour t true u

theorem isMixed_of_hasColour {c : Bool} {u : ℕ} (h₁ : HasColour t c u)
    (h₂ : HasColour t (!c) u) : IsMixed t u := by
  cases c
  · exact ⟨h₁, h₂⟩
  · exact ⟨h₂, h₁⟩

theorem GeneralizedSuffixTree.hasColour_iff (hT : GeneralizedSuffixTree s₁ s₂ t) {b : Bool}
    {u : ℕ} (hu : u < t.size) :
    HasColour t b u ↔ (∃ k, (t.getD u default).leaf = some (b, k)) ∨
      ∃ c, c < t.size ∧ c ≠ 0 ∧ (t.getD c default).parent = u ∧ HasColour t b c := by
  constructor
  · rintro ⟨w, hw, huw, k, hk⟩
    by_cases h : u = w
    · subst h
      exact Or.inl ⟨k, hk⟩
    · obtain ⟨c, hc, hc0, hcp, hcw⟩ := hT.exists_child hw huw h
      exact Or.inr ⟨c, hc, hc0, hcp, w, hw, hcw, k, hk⟩
  · rintro (⟨k, hk⟩ | ⟨c, hc, hc0, hcp, w, hw, hcw, k, hk⟩)
    · exact ⟨u, hu, IsAncestor.refl t u, k, hk⟩
    · have huc : IsAncestor t u c := by
        rw [← hcp]
        exact IsAncestor.parent t c
      exact ⟨w, hw, huc.trans hcw, k, hk⟩

theorem GeneralizedSuffixTree.hasColour_iff_prefix (hT : GeneralizedSuffixTree s₁ s₂ t)
    {b : Bool} {u : ℕ} (hu : u < t.size) :
    HasColour t b u ↔ ∃ k, k ≤ (sourceString s₁ s₂ b).length ∧
      nodeKey s₁ s₂ (t.getD u default) <+: suffixKey s₁ s₂ b k := by
  constructor
  · rintro ⟨w, hw, huw, k, hk⟩
    obtain ⟨hk', hkey, -⟩ := hT.leaf_spec hw hk
    refine ⟨k, hk', ?_⟩
    rw [← hkey]
    exact hT.nodeKey_prefix_of_isAncestor hw huw
  · rintro ⟨k, hk, hpre⟩
    obtain ⟨hl, hll⟩ := hT.leafNode_spec hk
    refine ⟨leafNode t b k, hl, hT.isAncestor_of_prefix hu hl ?_, k, hll⟩
    rw [hT.nodeKey_leafNode hk]
    exact hpre

theorem GeneralizedSuffixTree.isMixed_zero (hT : GeneralizedSuffixTree s₁ s₂ t) :
    IsMixed t 0 := by
  have hcol : ∀ b, HasColour t b 0 := fun b => by
    obtain ⟨hl, hll⟩ := hT.leafNode_spec (c := b) (Nat.zero_le _)
    exact ⟨leafNode t b 0, hl, hT.isAncestor_zero hl, 0, hll⟩
  exact ⟨hcol false, hcol true⟩

theorem GeneralizedSuffixTree.not_isMixed_of_leaf (hT : GeneralizedSuffixTree s₁ s₂ t) {v : ℕ}
    {c : Bool} {k : ℕ} (hv : v < t.size) (hl : (t.getD v default).leaf = some (c, k)) :
    ¬IsMixed t v := by
  intro hm
  have h : HasColour t (!c) v := by
    cases c
    · exact hm.2
    · exact hm.1
  obtain ⟨w, hw, hvw, k', hk'⟩ := h
  have hwv := hT.eq_of_isAncestor_leaf hv hw hl hvw
  subst hwv
  rw [hl] at hk'
  cases c <;> simp at hk'

-- Along the path from the leaf of the suffix at position `k` of the string selected by `c`, a
-- node has leaves of both strings below it exactly when its depth is at most the matching
-- statistic at `k`.
theorem GeneralizedSuffixTree.isMixed_iff (hT : GeneralizedSuffixTree s₁ s₂ t) {c : Bool}
    {k u : ℕ} (hk : k ≤ (sourceString s₁ s₂ c).length) (hu : u < t.size)
    (h : IsAncestor t u (leafNode t c k)) :
    IsMixed t u ↔ (t.getD u default).depth ≤
      matchingStatistic (sourceString s₁ s₂ c) (sourceString s₁ s₂ (!c)) k := by
  obtain ⟨hℓ, hℓl⟩ := hT.leafNode_spec hk
  have hpre : nodeKey s₁ s₂ (t.getD u default) <+: suffixKey s₁ s₂ c k := by
    rw [← hT.nodeKey_leafNode hk]
    exact hT.nodeKey_prefix_of_isAncestor hℓ h
  have hc : HasColour t c u := ⟨leafNode t c k, hℓ, h, k, hℓl⟩
  have hmix : IsMixed t u ↔ HasColour t (!c) u := by
    constructor
    · intro hm
      cases c
      · exact hm.2
      · exact hm.1
    · exact isMixed_of_hasColour hc
  rw [hmix, hT.hasColour_iff_prefix hu, ← hT.length_nodeKey hu]
  constructor
  · rintro ⟨k', -, hpre'⟩
    obtain ⟨w, hw, hw', hkey⟩ :=
      eq_map_inl_of_prefix_suffixKey (by cases c <;> simp) hpre hpre'
    rw [hkey, List.length_map]
    exact (isInfix_iff_length_le_matchingStatistic hw).mp
      (hw'.isInfix.trans (List.drop_suffix _ _).isInfix)
  · intro hle
    have hM := matchingStatistic_le (sourceString s₁ s₂ c) (sourceString s₁ s₂ (!c)) k
    rcases prefix_suffixKey_iff.mp hpre with ⟨w, hw, hkey⟩ | hkey
    · rw [hkey, List.length_map] at hle
      obtain ⟨k', hk', hw'⟩ := exists_prefix_drop_of_infix
        ((isInfix_iff_length_le_matchingStatistic hw).mpr hle)
      refine ⟨k', hk', ?_⟩
      rw [hkey]
      exact (hw'.map Sum.inl).trans (List.prefix_append _ _)
    · rw [hkey, length_suffixKey] at hle
      omega

/-! ### The deepest mixed ancestor -/

open Classical in
-- The deepest node with leaves of both strings below it on the path from node `v` to the root
-- (the root when there is none).
noncomputable def bestNode (t : Array TreeNode) (v : ℕ) : ℕ :=
  if IsMixed t v then v
  else if h : v ≠ 0 ∧ (t.getD v default).parent < v then bestNode t (t.getD v default).parent
  else 0
termination_by v
decreasing_by exact h.2

theorem bestNode_of_isMixed {v : ℕ} (hm : IsMixed t v) : bestNode t v = v := by
  rw [bestNode, if_pos hm]

theorem GeneralizedSuffixTree.bestNode_of_not_isMixed (hT : GeneralizedSuffixTree s₁ s₂ t)
    {v : ℕ} (hv : v < t.size) (h0 : v ≠ 0) (hm : ¬IsMixed t v) :
    bestNode t v = bestNode t (t.getD v default).parent := by
  rw [bestNode, if_neg hm, dif_pos ⟨h0, (hT.parent_spec hv h0).1⟩]

theorem bestNode_zero : bestNode t 0 = 0 := by
  rw [bestNode]
  split_ifs with h₁ h₂ <;> first | rfl | exact absurd rfl h₂.1

theorem GeneralizedSuffixTree.bestNode_spec (hT : GeneralizedSuffixTree s₁ s₂ t) {v : ℕ}
    (hv : v < t.size) :
    IsAncestor t (bestNode t v) v ∧ IsMixed t (bestNode t v) ∧
      ∀ x, IsAncestor t x v → IsAncestor t (bestNode t v) x → x ≠ bestNode t v →
        ¬IsMixed t x := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    by_cases hm : IsMixed t v
    · rw [bestNode_of_isMixed hm]
      refine ⟨IsAncestor.refl t v, hm, fun x hxv hvx hne => ?_⟩
      exact absurd (le_antisymm (hT.isAncestor_le hv hxv)
        (hT.isAncestor_le (hT.isAncestor_lt_size hv hxv) hvx)) hne
    · by_cases h0 : v = 0
      · subst h0
        exact absurd hT.isMixed_zero hm
      · have hp := (hT.parent_spec hv h0).1
        obtain ⟨h1, h2, h3⟩ := ih _ hp (hT.parent_lt_size hv)
        rw [hT.bestNode_of_not_isMixed hv h0 hm]
        refine ⟨IsAncestor.of_parent h1, h2, fun x hxv hbx hne => ?_⟩
        by_cases hxv' : x = v
        · rw [hxv']
          exact hm
        · exact h3 x (hT.isAncestor_parent_of_ne hxv hxv').2 hbx hne

theorem GeneralizedSuffixTree.bestNode_lt_size (hT : GeneralizedSuffixTree s₁ s₂ t) {v : ℕ}
    (hv : v < t.size) : bestNode t v < t.size :=
  hT.isAncestor_lt_size hv (hT.bestNode_spec hv).1

-- The deepest mixed ancestor of the leaf of the suffix at position `k` of the string selected by
-- `c` has depth the matching statistic at `k`.
theorem GeneralizedSuffixTree.depth_bestNode (hT : GeneralizedSuffixTree s₁ s₂ t) {c : Bool}
    {k : ℕ} (hk : k ≤ (sourceString s₁ s₂ c).length) :
    (t.getD (bestNode t (leafNode t c k)) default).depth =
      matchingStatistic (sourceString s₁ s₂ c) (sourceString s₁ s₂ (!c)) k := by
  obtain ⟨hℓ, hℓl⟩ := hT.leafNode_spec hk
  have hkeyℓ := hT.nodeKey_leafNode hk
  obtain ⟨hβℓ, hβm, hβmax⟩ := hT.bestNode_spec hℓ
  have hβ := hT.bestNode_lt_size hℓ
  have hle := (hT.isMixed_iff hk hβ hβℓ).mp hβm
  refine le_antisymm hle ?_
  by_contra hlt
  push_neg at hlt
  -- The longest prefix of the suffix that occurs in the other string.
  have hM := matchingStatistic_le (sourceString s₁ s₂ c) (sourceString s₁ s₂ (!c)) k
  have hwlen := length_take_matchingStatistic (sourceString s₁ s₂ c) (sourceString s₁ s₂ (!c)) k
  obtain ⟨k', hk', hw'⟩ := exists_prefix_drop_of_infix
    (take_matchingStatistic_isInfix (sourceString s₁ s₂ c) (sourceString s₁ s₂ (!c)) k)
  set w := ((sourceString s₁ s₂ c).drop k).take
    (matchingStatistic (sourceString s₁ s₂ c) (sourceString s₁ s₂ (!c)) k) with hwdef
  have hwK : w.map Sum.inl <+: suffixKey s₁ s₂ c k :=
    ((List.take_prefix _ _).map Sum.inl).trans (List.prefix_append _ _)
  have hwK' : w.map Sum.inl <+: suffixKey s₁ s₂ (!c) k' :=
    (hw'.map Sum.inl).trans (List.prefix_append _ _)
  obtain ⟨hℓ', hℓ'l⟩ := hT.leafNode_spec hk'
  have hkeyℓ' := hT.nodeKey_leafNode hk'
  -- The key of the deepest mixed ancestor is a proper prefix of `w`.
  have hβK : nodeKey s₁ s₂ (t.getD (bestNode t (leafNode t c k)) default) <+:
      suffixKey s₁ s₂ c k := by
    rw [← hkeyℓ]
    exact hT.nodeKey_prefix_of_isAncestor hℓ hβℓ
  have hβw : nodeKey s₁ s₂ (t.getD (bestNode t (leafNode t c k)) default) <+: w.map Sum.inl :=
    List.prefix_of_prefix_length_le hβK hwK
      (by rw [hT.length_nodeKey hβ, List.length_map, hwlen]; omega)
  have hβℓ' : IsAncestor t (bestNode t (leafNode t c k)) (leafNode t (!c) k') :=
    hT.isAncestor_of_prefix hβ hℓ' (by rw [hkeyℓ']; exact hβw.trans hwK')
  have hβne : bestNode t (leafNode t c k) ≠ leafNode t c k := by
    intro he
    exact hT.not_isMixed_of_leaf hℓ hℓl (he ▸ hβm)
  have hβne' : bestNode t (leafNode t c k) ≠ leafNode t (!c) k' := by
    intro he
    exact hT.not_isMixed_of_leaf hℓ' hℓ'l (he ▸ hβm)
  obtain ⟨x, hx, hx0, hxp, hxℓ⟩ := hT.exists_child hℓ hβℓ hβne
  obtain ⟨y, hy, hy0, hyp, hyℓ'⟩ := hT.exists_child hℓ' hβℓ' hβne'
  have hβx : IsAncestor t (bestNode t (leafNode t c k)) x := by
    rw [← hxp]
    exact IsAncestor.parent t x
  have hxβ : x ≠ bestNode t (leafNode t c k) := by
    intro he
    have := (hT.parent_spec hx hx0).1
    omega
  have hxm := hβmax x hxℓ hβx hxβ
  by_cases hxy : x = y
  · subst hxy
    exact hxm (isMixed_of_hasColour (c := c) ⟨leafNode t c k, hℓ, hxℓ, k, hℓl⟩
      ⟨leafNode t (!c) k', hℓ', hyℓ', k', hℓ'l⟩)
  · have hsib := hT.sibling_spec hx hy hx0 hy0 hxy (hxp.trans hyp.symm)
    have hdx := (hT.parent_spec hx hx0).2.1
    have hdy := (hT.parent_spec hy hy0).2.1
    rw [hxp] at hsib hdx
    rw [hyp] at hsib hdy
    have e1 := getElem?_eq_of_prefix
      (by rw [← hkeyℓ]; exact hT.nodeKey_prefix_of_isAncestor hℓ hxℓ :
        nodeKey s₁ s₂ (t.getD x default) <+: suffixKey s₁ s₂ c k)
      (i := (t.getD (bestNode t (leafNode t c k)) default).depth)
      (by rw [hT.length_nodeKey hx]; exact hdx)
    have e2 := getElem?_eq_of_prefix
      (by rw [← hkeyℓ']; exact hT.nodeKey_prefix_of_isAncestor hℓ' hyℓ' :
        nodeKey s₁ s₂ (t.getD y default) <+: suffixKey s₁ s₂ (!c) k')
      (i := (t.getD (bestNode t (leafNode t c k)) default).depth)
      (by rw [hT.length_nodeKey hy]; exact hdy)
    have e3 := getElem?_eq_of_prefix hwK
      (i := (t.getD (bestNode t (leafNode t c k)) default).depth)
      (by rw [List.length_map, hwlen]; exact hlt)
    have e4 := getElem?_eq_of_prefix hwK'
      (i := (t.getD (bestNode t (leafNode t c k)) default).depth)
      (by rw [List.length_map, hwlen]; exact hlt)
    exact hsib (e1.symm.trans (e3.trans (e4.symm.trans e2)))

-- The key of the deepest mixed ancestor of the leaf of a suffix is its longest prefix occurring
-- in the other string.
theorem GeneralizedSuffixTree.nodeKey_bestNode (hT : GeneralizedSuffixTree s₁ s₂ t) {c : Bool}
    {k : ℕ} (hk : k ≤ (sourceString s₁ s₂ c).length) :
    nodeKey s₁ s₂ (t.getD (bestNode t (leafNode t c k)) default) =
      (((sourceString s₁ s₂ c).drop k).take
        (matchingStatistic (sourceString s₁ s₂ c) (sourceString s₁ s₂ (!c)) k)).map Sum.inl := by
  obtain ⟨hℓ, -⟩ := hT.leafNode_spec hk
  have hβ := hT.bestNode_lt_size hℓ
  have hβK : nodeKey s₁ s₂ (t.getD (bestNode t (leafNode t c k)) default) <+:
      suffixKey s₁ s₂ c k := by
    rw [← hT.nodeKey_leafNode hk]
    exact hT.nodeKey_prefix_of_isAncestor hℓ (hT.bestNode_spec hℓ).1
  have hwK : (((sourceString s₁ s₂ c).drop k).take
      (matchingStatistic (sourceString s₁ s₂ c) (sourceString s₁ s₂ (!c)) k)).map Sum.inl <+:
        suffixKey s₁ s₂ c k :=
    ((List.take_prefix _ _).map Sum.inl).trans (List.prefix_append _ _)
  have hlen : (nodeKey s₁ s₂ (t.getD (bestNode t (leafNode t c k)) default)).length =
      ((((sourceString s₁ s₂ c).drop k).take
        (matchingStatistic (sourceString s₁ s₂ c) (sourceString s₁ s₂ (!c)) k)).map
          Sum.inl).length := by
    rw [hT.length_nodeKey hβ, hT.depth_bestNode hk, List.length_map,
      length_take_matchingStatistic]
  exact (List.prefix_of_prefix_length_le hβK hwK hlen.le).eq_of_length hlen

theorem GeneralizedSuffixTree.nodeWord_bestNode (hT : GeneralizedSuffixTree s₁ s₂ t) {c : Bool}
    {k : ℕ} (hk : k ≤ (sourceString s₁ s₂ c).length) :
    nodeWord s₁ s₂ t (bestNode t (leafNode t c k)) =
      ((sourceString s₁ s₂ c).drop k).take
        (matchingStatistic (sourceString s₁ s₂ c) (sourceString s₁ s₂ (!c)) k) :=
  nodeWord_eq_of_nodeKey_eq (hT.nodeKey_bestNode hk)

/-! ### The number of nodes -/

theorem GeneralizedSuffixTree.size_le (hT : GeneralizedSuffixTree s₁ s₂ t) :
    t.size ≤ 2 * (s₁.length + s₂.length) + 3 := by
  classical
  have hpos := hT.size_pos
  -- Leaves: at most one node per terminated suffix.
  set Lf := (Finset.range t.size).filter (fun v => (t.getD v default).leaf ≠ none) with hLf
  set In := (Finset.range t.size).filter (fun v => ¬(t.getD v default).leaf ≠ none) with hIn
  have hsplit : Lf.card + In.card = t.size := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.range t.size)
      (fun v => (t.getD v default).leaf ≠ none)
    rw [Finset.card_range] at h
    exact h
  let g : ℕ → Bool × ℕ := fun v => ((t.getD v default).leaf).getD (false, 0)
  have hg : ∀ v ∈ Lf, (t.getD v default).leaf = some (g v) := by
    intro v hv
    rw [hLf, Finset.mem_filter] at hv
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hv.2
    simp [g, hp]
  have hinj : Set.InjOn g Lf := by
    intro v hv w hw hvw
    have hv' := hv
    have hw' := hw
    rw [Finset.mem_coe, hLf, Finset.mem_filter, Finset.mem_range] at hv' hw'
    have h1 := hT.eq_leafNode hv'.1 (hg v hv)
    have h2 := hT.eq_leafNode hw'.1 (hg w hw)
    rw [h1, h2, hvw]
  have hmaps : Lf.image g ⊆ (Finset.range (s₁.length + 1)).image (fun k => (false, k)) ∪
      (Finset.range (s₂.length + 1)).image (fun k => (true, k)) := by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    have hv' := hv
    rw [hLf, Finset.mem_filter, Finset.mem_range] at hv'
    have hl := hg v hv
    generalize g v = p at hl ⊢
    obtain ⟨c, k⟩ := p
    have hk := (hT.leaf_spec hv'.1 hl).1
    cases c
    · rw [sourceString_false] at hk
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)
    · rw [sourceString_true] at hk
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)
  have hLfcard : Lf.card ≤ s₁.length + s₂.length + 2 := by
    rw [← Finset.card_image_of_injOn hinj]
    refine (Finset.card_le_card hmaps).trans ((Finset.card_union_le _ _).trans ?_)
    have e1 := Finset.card_image_le (s := Finset.range (s₁.length + 1)) (f := fun k => (false, k))
    have e2 := Finset.card_image_le (s := Finset.range (s₂.length + 1)) (f := fun k => (true, k))
    rw [Finset.card_range] at e1 e2
    omega
  -- Internal nodes: each has at least two children.
  set S := (Finset.range t.size).erase 0 with hS
  have hScard : S.card = t.size - 1 := by
    rw [hS, Finset.card_erase_of_mem (Finset.mem_range.mpr hpos), Finset.card_range]
  have hmapsto : (S : Set ℕ).MapsTo (fun u => (t.getD u default).parent) In := by
    intro u hu
    rw [Finset.mem_coe, hS, Finset.mem_erase, Finset.mem_range] at hu
    rw [Finset.mem_coe, hIn, Finset.mem_filter, Finset.mem_range]
    refine ⟨hT.parent_lt_size hu.2, ?_⟩
    intro hne
    obtain ⟨⟨c, k⟩, hck⟩ := Option.ne_none_iff_exists'.mp hne
    exact (hT.leaf_spec (hT.parent_lt_size hu.2) hck).2.2 ⟨u, hu.2, hu.1, rfl⟩
  have htwo : ∀ p ∈ In, 2 ≤ (S.filter fun u => (t.getD u default).parent = p).card := by
    intro p hp
    rw [hIn, Finset.mem_filter, Finset.mem_range, not_not] at hp
    obtain ⟨u, z, hu, hz, hu0, hz0, huz, hup, hzp⟩ := hT.internal_spec hp.1 hp.2
    have hsub : ({u, z} : Finset ℕ) ⊆ S.filter fun u => (t.getD u default).parent = p := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_filter, hS, Finset.mem_erase, Finset.mem_range]
      rcases hx with rfl | rfl
      · exact ⟨⟨hu0, hu⟩, hup⟩
      · exact ⟨⟨hz0, hz⟩, hzp⟩
    calc 2 = ({u, z} : Finset ℕ).card := (Finset.card_pair_eq_two_iff.mpr huz).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hsum : In.card * 2 ≤ S.card := by
    rw [Finset.card_eq_sum_card_fiberwise hmapsto]
    have h := Finset.card_nsmul_le_sum In
      (fun p => (S.filter fun u => (t.getD u default).parent = p).card) 2 htwo
    rw [smul_eq_mul] at h
    exact h
  rw [hScard] at hsum
  omega

end Tree

end WantedExt.Biology.IrredundantCommonSubwordsWanted
