/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TreeDietSeparation
public import Mathlib.Algebra.BigOperators.WithTop

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The recurrence for the cells of the tree-diet dynamic program

Let `T` be a rooted tree of bags whose bags containing each vertex are connected. Marchand, Ponty
and Bulteau compute the table cells `c(Xᵢ, f)` (`cell`) of their dynamic program by a recurrence
over the children of `i` (`recurrence`, their Theorem 6). For a coloring `f` of the bag of `i`
with at most `tw' + 1` green vertices, the cell equals the right-hand side of the recurrence on the
table itself.

## Main results

* `cell_eq_recurrence`: if `T` has connected occurrences, `f` is a coloring of the bag of `i`
  (red outside it) with at most `tw' + 1` green vertices, then
  `cell G tw' i f = recurrence G (cell G tw') i f` (Theorem 6).

## Implementation notes

The proof follows the source's proof of Theorem 6. For an admissible coloring `col` of the subtree
of `i`, the edges green together strictly below `i` but not in the bag of `i` are, child by child,
those green together at the child `j` but not at `i` (`count`) and those green together strictly
below `j` but not at `j` (`card_belowEdges_eq_sum`). Two facts on green occurrences, for colorings
valid in the subtree of `i`, give this partition: a vertex green at a node and at one of its
ancestors is green in between (`IsValidBelow.mem_greenBag_parent_iterate`), and a vertex green in
the subtrees of two children of `i` is green at `i` (`IsValidBelow.mem_greenBag_of_mem_children`).
Conversely, compatible colorings of the children's bags and admissible colorings of their subtrees
glue to an admissible coloring of the subtree of `i`, by the recursive form of validity in a
subtree (`isValidBelow_iff`).

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, section "FPT algorithm": Theorem 6 and its proof.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.TreeDiet

open Finset

namespace RootedBagTree

variable {V : Type*}

/-! ### Children and subtrees -/

section Children

variable (T : RootedBagTree V)

theorem mem_children_iff {i j : Fin (T.n + 1)} :
    j ∈ T.children i ↔ j ≠ 0 ∧ T.parent j = i := by
  simp [children]

theorem mem_childrenWith_iff [DecidableEq V] {i j : Fin (T.n + 1)} {v : V} :
    j ∈ T.childrenWith i v ↔ j ∈ T.children i ∧ v ∈ T.bag j := by
  simp [childrenWith]

theorem lt_child_of_mem_children {i j : Fin (T.n + 1)} (hj : j ∈ T.children i) : i < j := by
  obtain ⟨hj0, rfl⟩ := T.mem_children_iff.1 hj
  exact T.parent_lt j hj0

theorem mem_subtree_of_mem_children {i j : Fin (T.n + 1)} (hj : j ∈ T.children i) :
    j ∈ T.subtree i :=
  T.mem_subtree_iff.2 ⟨1, by simpa using (T.mem_children_iff.1 hj).2⟩

theorem notMem_subtree_of_mem_children {i j : Fin (T.n + 1)} (hj : j ∈ T.children i) :
    i ∉ T.subtree j := fun h =>
  absurd (T.le_of_mem_subtree h) (not_le.2 (T.lt_child_of_mem_children hj))

-- Every iterate of the parent map above a child of `i` is at most `i`.
theorem parent_iterate_le_of_mem_children {i j : Fin (T.n + 1)} (hj : j ∈ T.children i)
    {r : ℕ} (hr : 0 < r) : T.parent^[r] j ≤ i := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [Function.iterate_succ_apply, (T.mem_children_iff.1 hj).2]
  exact T.parent_iterate_le r i

-- A node of the subtree of `i` other than `i` lies in the subtree of a child of `i`.
theorem exists_mem_children_of_mem_subtree {i k : Fin (T.n + 1)} (hk : k ∈ T.subtree i)
    (hki : k ≠ i) : ∃ j ∈ T.children i, k ∈ T.subtree j := by
  classical
  have hex : ∃ a, T.parent^[a] k = i := T.mem_subtree_iff.1 hk
  have ha0 : Nat.find hex ≠ 0 := fun h => hki (by simpa [h] using Nat.find_spec hex)
  obtain ⟨b, hb⟩ : ∃ b, Nat.find hex = b + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hpar : T.parent (T.parent^[b] k) = i := by
    rw [← Function.iterate_succ_apply' T.parent, Nat.succ_eq_add_one, ← hb]
    exact Nat.find_spec hex
  have hne : T.parent^[b] k ≠ i := Nat.find_min hex (by omega)
  refine ⟨T.parent^[b] k, T.mem_children_iff.2 ⟨fun h0 => hne ?_, hpar⟩,
    T.mem_subtree_iff.2 ⟨b, rfl⟩⟩
  rw [← hpar, h0, T.parent_zero]

-- The subtrees of two children of a node are disjoint.
theorem eq_of_mem_subtree_of_mem_children {i j₁ j₂ k : Fin (T.n + 1)}
    (h₁ : j₁ ∈ T.children i) (h₂ : j₂ ∈ T.children i) (hk₁ : k ∈ T.subtree j₁)
    (hk₂ : k ∈ T.subtree j₂) : j₁ = j₂ := by
  obtain ⟨p, hp⟩ := T.mem_subtree_iff.1 hk₁
  obtain ⟨q, hq⟩ := T.mem_subtree_iff.1 hk₂
  rcases le_total p q with hpq | hqp
  · rcases Nat.eq_or_lt_of_le hpq with rfl | hlt
    · exact hp.symm.trans hq
    · have : T.parent^[q - p] j₁ = j₂ := by
        rw [← hp, ← Function.iterate_add_apply, Nat.sub_add_cancel hpq, hq]
      exact absurd (this ▸ T.parent_iterate_le_of_mem_children h₁ (by omega))
        (not_le.2 (T.lt_child_of_mem_children h₂))
  · rcases Nat.eq_or_lt_of_le hqp with rfl | hlt
    · exact hp.symm.trans hq
    · have : T.parent^[p - q] j₂ = j₁ := by
        rw [← hq, ← Function.iterate_add_apply, Nat.sub_add_cancel hqp, hp]
      exact absurd (this ▸ T.parent_iterate_le_of_mem_children h₂ (by omega))
        (not_le.2 (T.lt_child_of_mem_children h₁))

-- The parent of a node of a subtree other than its root is in the subtree.
theorem parent_mem_subtree {j k : Fin (T.n + 1)} (hk : k ∈ T.subtree j) (hkj : k ≠ j) :
    T.parent k ∈ T.subtree j := by
  obtain ⟨a, ha⟩ := T.mem_subtree_iff.1 hk
  rcases a with _ | a
  · exact absurd ha hkj
  · exact T.mem_subtree_iff.2 ⟨a, by rwa [Function.iterate_succ_apply] at ha⟩

end Children

/-! ### Occurrences along upward paths -/

-- With connected occurrences, a vertex in the bags of a node and of one of its ancestors is in
-- every bag between them.
theorem IsConnectedOccurrences.mem_bag_parent_iterate {T : RootedBagTree V}
    (hT : T.IsConnectedOccurrences) {v : V} {x : Fin (T.n + 1)} {a : ℕ} (hx : v ∈ T.bag x)
    (hy : v ∈ T.bag (T.parent^[a] x)) {m : ℕ} (hm : m ≤ a) : v ∈ T.bag (T.parent^[m] x) := by
  obtain ⟨k, l, hkl, hk, -⟩ := hT v x _ hx hy
  have hkn := k.isLt
  by_cases hak : m ≤ k.val
  · exact hk ⟨m, by omega⟩ (Fin.le_iff_val_le_val.2 hak)
  · -- The common ancestor `parent^[k] x` lies above `parent^[a] x` on the same path, so it is the
    -- root, and so is every node of the path past it.
    have hc : T.parent^[k.val] x = 0 := by
      by_contra hc0
      have hlt := T.parent_iterate_lt (k := l.val + a - k.val) (by omega) hc0
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), Function.iterate_add_apply,
        ← hkl] at hlt
      exact lt_irrefl _ hlt
    have : T.parent^[m] x = T.parent^[k.val] x := by
      rw [show m = (m - k.val) + k.val by omega, Function.iterate_add_apply, hc,
        T.parent_iterate_zero]
    rw [this]
    exact hk k le_rfl

section Colors

variable [DecidableEq V] {T : RootedBagTree V} {col : Fin (T.n + 1) → V → Color}

omit [DecidableEq V] in
theorem mem_greenBag_iff {k : Fin (T.n + 1)} {v : V} :
    v ∈ T.greenBag col k ↔ v ∈ T.bag k ∧ col k v = .green :=
  mem_filter

-- A vertex green at a node and at one of its ancestors, below which the coloring is valid, is
-- green at every node between them.
theorem IsValidBelow.mem_greenBag_parent_iterate (hT : T.IsConnectedOccurrences) {w : V}
    {x : Fin (T.n + 1)} {a : ℕ} (hv : T.IsValidBelow col (T.parent^[a] x))
    (hx : w ∈ T.greenBag col x) (hy : w ∈ T.greenBag col (T.parent^[a] x)) {m : ℕ}
    (hm : m ≤ a) : w ∈ T.greenBag col (T.parent^[m] x) := by
  rw [mem_greenBag_iff] at hx hy ⊢
  have hw : ∀ m ≤ a, w ∈ T.bag (T.parent^[m] x) := fun m hm =>
    hT.mem_bag_parent_iterate hx.1 hy.1 hm
  exact ⟨hw m hm, hv.eq_green hw (by simp [hx.2]) hy.2 hm⟩

-- A vertex green at two nodes of the subtrees of two distinct children of `i`, when the coloring
-- is valid in the subtree of `i`, is green at `i`.
theorem IsValidBelow.mem_greenBag_of_mem_children (hT : T.IsConnectedOccurrences) {w : V}
    {i j₁ j₂ k₁ k₂ : Fin (T.n + 1)} (hv : T.IsValidBelow col i) (h₁ : j₁ ∈ T.children i)
    (h₂ : j₂ ∈ T.children i) (hj : j₁ ≠ j₂) (hk₁ : k₁ ∈ T.subtree j₁) (hk₂ : k₂ ∈ T.subtree j₂)
    (hw₁ : w ∈ T.greenBag col k₁) (hw₂ : w ∈ T.greenBag col k₂) : w ∈ T.greenBag col i := by
  obtain ⟨p, hp⟩ := T.mem_subtree_iff.1 hk₁
  obtain ⟨q, hq⟩ := T.mem_subtree_iff.1 hk₂
  have hpi : T.parent^[p + 1] k₁ = i := by
    rw [Function.iterate_succ_apply', hp, (T.mem_children_iff.1 h₁).2]
  have hqi : T.parent^[q + 1] k₂ = i := by
    rw [Function.iterate_succ_apply', hq, (T.mem_children_iff.1 h₂).2]
  -- A node `parent^[r] k₁` with `r ≤ p` lies in the subtree of `j₁`, and likewise for `k₂`.
  have hs₁ : ∀ r ≤ p, T.parent^[r] k₁ ∈ T.subtree j₁ := fun r hr =>
    hp ▸ T.parent_iterate_mem_subtree hr k₁
  have hs₂ : ∀ r ≤ q, T.parent^[r] k₂ ∈ T.subtree j₂ := fun r hr =>
    hq ▸ T.parent_iterate_mem_subtree hr k₂
  -- A node `parent^[r] k₁` with `r > p` is at most `i`.
  have hle₁ : ∀ r, p < r → T.parent^[r] k₁ ≤ i := fun r hr => by
    rw [show r = (r - (p + 1)) + (p + 1) by omega, Function.iterate_add_apply, hpi]
    exact T.parent_iterate_le _ i
  have hle₂ : ∀ r, q < r → T.parent^[r] k₂ ≤ i := fun r hr => by
    rw [show r = (r - (q + 1)) + (q + 1) by omega, Function.iterate_add_apply, hqi]
    exact T.parent_iterate_le _ i
  have hlt₁ := T.lt_child_of_mem_children h₁
  have hlt₂ := T.lt_child_of_mem_children h₂
  -- Two upward paths from `k₁` and `k₂` that meet below `i` would meet in both subtrees.
  have key : ∀ r s, T.parent^[r] k₁ = T.parent^[s] k₂ → p < r ∧ q < s := by
    intro r s hrs
    by_cases hr : r ≤ p <;> by_cases hs : s ≤ q
    · exact absurd (T.eq_of_mem_subtree_of_mem_children h₁ h₂ (hs₁ r hr) (hrs ▸ hs₂ s hs)) hj
    · exact absurd ((T.le_of_mem_subtree (hs₁ r hr)).trans (hrs ▸ hle₂ s (by omega)))
        (not_le.2 hlt₁)
    · exact absurd ((T.le_of_mem_subtree (hs₂ s hs)).trans (hrs ▸ hle₁ r (by omega)))
        (not_le.2 hlt₂)
    · exact ⟨by omega, by omega⟩
  rw [mem_greenBag_iff] at hw₁ hw₂
  obtain ⟨k, l, hkl, hk, hl⟩ := hT w k₁ k₂ hw₁.1 hw₂.1
  obtain ⟨hpk, hql⟩ := key k l hkl
  have hb₁ : ∀ m ≤ p + 1, w ∈ T.bag (T.parent^[m] k₁) := fun m hm =>
    hk ⟨m, by have := k.isLt; omega⟩ (Fin.le_iff_val_le_val.2 (by simp; omega))
  have hb₂ : ∀ m ≤ q + 1, w ∈ T.bag (T.parent^[m] k₂) := fun m hm =>
    hl ⟨m, by have := l.isLt; omega⟩ (Fin.le_iff_val_le_val.2 (by simp; omega))
  obtain ⟨a', ha', b', hb', hab, hga, hgb⟩ := (hpi ▸ hv : T.IsValidBelow col _).exists_green_paths
    hw₁.2 hw₂.2 (hpi.trans hqi.symm) hb₁ hb₂
  obtain ⟨ha'', hb''⟩ := key a' b' hab
  have ha'eq : a' = p + 1 := by omega
  subst ha'eq
  rw [mem_greenBag_iff, ← hpi]
  exact ⟨hb₁ _ le_rfl, hga _ le_rfl⟩

/-! ### Validity in a subtree, child by child -/

-- Validity in the subtree of `i` is (R4) at `i` and, at every child `j` of `i`, the rules
-- (R1)–(R3) at `j` and validity in the subtree of `j`.
theorem isValidBelow_iff {i : Fin (T.n + 1)} :
    T.IsValidBelow col i ↔ T.RuleFour col i ∧ ∀ j ∈ T.children i,
      (T.RuleOne col j ∧ T.RuleTwo col j ∧ T.RuleThree col j) ∧ T.IsValidBelow col j := by
  refine ⟨fun h => ⟨(h i (T.mem_subtree_self i)).2, fun j hj =>
    ⟨(h j (T.mem_subtree_of_mem_children hj)).1 (T.lt_child_of_mem_children hj).ne',
      h.mono (T.mem_subtree_of_mem_children hj)⟩⟩, fun ⟨h4, hch⟩ k hk => ?_⟩
  by_cases hki : k = i
  · subst hki
    exact ⟨fun h => absurd rfl h, h4⟩
  · obtain ⟨j, hj, hkj⟩ := T.exists_mem_children_of_mem_subtree hk hki
    refine ⟨fun _ => ?_, ((hch j hj).2 k hkj).2⟩
    by_cases hk' : k = j
    · subst hk'
      exact (hch k hj).1
    · exact ((hch j hj).2 k hkj).1 hk'

-- Validity in the subtree of `j` depends only on the colors at the nodes of that subtree.
theorem IsValidBelow.congr {col' : Fin (T.n + 1) → V → Color} {j : Fin (T.n + 1)}
    (h : T.IsValidBelow col j) (hc : ∀ k ∈ T.subtree j, col k = col' k) :
    T.IsValidBelow col' j := by
  intro k hk
  have hkc := hc k hk
  refine ⟨fun hkj => ?_, ?_⟩
  · have hpc := hc _ (T.parent_mem_subtree hk hkj)
    obtain ⟨h1, h2, h3⟩ := (h k hk).1 hkj
    refine ⟨fun v hv hv' => ?_, fun hk0 v hv hv' hg => ?_, fun hk0 v hv hv' hr => ?_⟩
    · rw [← hkc]
      exact h1 v hv hv'
    · rw [← hkc]
      exact h2 hk0 v hv hv' (by rw [hpc]; exact hg)
    · rw [← hkc]
      exact h3 hk0 v hv hv' (by rw [hpc]; exact hr)
  · intro v hv ho hex
    have hch : ∀ j' ∈ T.childrenWith k v, col j' = col' j' := fun j' hj' =>
      hc j' (T.mem_subtree_trans hk (T.mem_subtree_of_mem_children
        (T.mem_childrenWith_iff.1 hj').1))
    obtain ⟨j₀, hj₀, hj₀r, hrest⟩ := (h k hk).2 v hv (by rw [hkc]; exact ho) hex
    refine ⟨j₀, hj₀, by rw [← hch j₀ hj₀]; exact hj₀r, fun j' hj' hne => ?_⟩
    rw [← hch j' hj']
    exact hrest j' hj' hne

-- Two children containing an orange vertex of their parent in which it is not red are equal,
-- under (R4) at the parent.
theorem RuleFour.eq_of_ne_red {i : Fin (T.n + 1)} (h : T.RuleFour col i) {v : V}
    (hv : v ∈ T.bag i) (ho : col i v = .orange) {j₁ j₂ : Fin (T.n + 1)}
    (h₁ : j₁ ∈ T.childrenWith i v) (h₂ : j₂ ∈ T.childrenWith i v) (hr₁ : col j₁ v ≠ .red)
    (hr₂ : col j₂ v ≠ .red) : j₁ = j₂ := by
  obtain ⟨j, -, -, hrest⟩ := h v hv ho ⟨j₁, h₁⟩
  by_contra hne
  by_cases hj : j₁ = j
  · exact hr₂ (hrest j₂ h₂ fun h => hne (hj.trans h.symm))
  · exact hr₁ (hrest j₁ h₁ hj)

end Colors

/-! ### The partition of the edges below a node -/

section Edges

variable [DecidableEq V] [Fintype V] {T : RootedBagTree V} {col : Fin (T.n + 1) → V → Color}

-- The green vertices of a coloring `f` of the bag of `i` (red outside it) that `col` takes at `i`
-- are the green part of the bag of `i`.
theorem greens_eq_greenBag {i : Fin (T.n + 1)} {f : V → Color} (hf : f ∈ bagColorings (T.bag i))
    (hfi : ∀ v ∈ T.bag i, col i v = f v) : greens f = T.greenBag col i := by
  ext v
  rw [greens, mem_filter, mem_greenBag_iff]
  by_cases hv : v ∈ T.bag i
  · simp [hv, hfi v hv]
  · have := Fintype.mem_piFinset.1 hf v
    simp only [hv, ↓reduceIte, mem_singleton] at this
    simp [hv, this]

theorem mem_count_restrict_right_iff (T : RootedBagTree V) (G : SimpleGraph V)
    [DecidableRel G.Adj] (col : Fin (T.n + 1) → V → Color) (f : V → Color) (j : Fin (T.n + 1))
    (e : Sym2 V) :
    e ∈ count G f (T.restrict col j) ↔
      e ∈ G.edgeFinset ∧ e ∈ (T.greenBag col j).sym2 ∧ e ∉ (greens f).sym2 := by
  simp only [count, mem_filter, greens_restrict]

-- Both ends of an edge green at a node of the subtree of a child `j` of `i` and at `i` are green
-- at `j`.
omit [Fintype V] in
theorem IsValidBelow.mem_sym2_greenBag_of_mem_subtree (hT : T.IsConnectedOccurrences)
    {i j k : Fin (T.n + 1)} (hv : T.IsValidBelow col i) (hj : j ∈ T.children i)
    (hk : k ∈ T.subtree j) {e : Sym2 V} (hek : e ∈ (T.greenBag col k).sym2)
    (hei : e ∈ (T.greenBag col i).sym2) : e ∈ (T.greenBag col j).sym2 := by
  obtain ⟨p, hp⟩ := T.mem_subtree_iff.1 hk
  have hpi : T.parent^[p + 1] k = i := by
    rw [Function.iterate_succ_apply', hp, (T.mem_children_iff.1 hj).2]
  rw [mem_sym2_iff] at hek hei ⊢
  intro w hw
  rw [← hp]
  exact (hpi ▸ hv : T.IsValidBelow col _).mem_greenBag_parent_iterate hT (hek w hw)
    (by rw [hpi]; exact hei w hw) (by omega)

-- For a coloring valid in the subtree of `i` that agrees at `i` with a bag coloring `f`, the
-- edges green together strictly below `i` but not at `i` are, child by child, those green together
-- strictly below the child `j` but not at `j`, and those green together at `j` but not under `f`.
theorem card_belowEdges_eq_sum (hT : T.IsConnectedOccurrences) (G : SimpleGraph V)
    [DecidableRel G.Adj] {i : Fin (T.n + 1)} (hv : T.IsValidBelow col i) {f : V → Color}
    (hf : f ∈ bagColorings (T.bag i)) (hfi : ∀ v ∈ T.bag i, col i v = f v) :
    (T.belowEdges G col i).card = ∑ j ∈ T.children i,
      ((T.belowEdges G col j).card + (count G f (T.restrict col j)).card) := by
  have hgf := greens_eq_greenBag hf hfi
  -- An edge of the part of the child `j` is green together at a node of the subtree of `j`, and
  -- not at `i`.
  have hpart : ∀ j ∈ T.children i, ∀ e ∈ T.belowEdges G col j ∪ count G f (T.restrict col j),
      e ∈ G.edgeFinset ∧ (∃ k ∈ T.subtree j, e ∈ (T.greenBag col k).sym2) ∧
        e ∉ (T.greenBag col i).sym2 := by
    intro j hj e he
    rcases mem_union.1 he with he | he
    · obtain ⟨heG, ⟨k, hk, -, hek⟩, hej⟩ := mem_filter.1 he
      exact ⟨heG, ⟨k, hk, hek⟩, fun hei =>
        hej (hv.mem_sym2_greenBag_of_mem_subtree hT hj hk hek hei)⟩
    · obtain ⟨heG, hej, hei⟩ := (T.mem_count_restrict_right_iff G col f j e).1 he
      exact ⟨heG, ⟨j, T.mem_subtree_self j, hej⟩, hgf ▸ hei⟩
  have heq : T.belowEdges G col i =
      (T.children i).biUnion fun j => T.belowEdges G col j ∪ count G f (T.restrict col j) := by
    ext e
    rw [mem_biUnion]
    constructor
    · intro he
      obtain ⟨heG, ⟨k, hk, hki, hek⟩, hei⟩ := mem_filter.1 he
      obtain ⟨j, hj, hkj⟩ := T.exists_mem_children_of_mem_subtree hk hki
      refine ⟨j, hj, ?_⟩
      by_cases hej : e ∈ (T.greenBag col j).sym2
      · exact mem_union_right _ ((T.mem_count_restrict_right_iff G col f j e).2
          ⟨heG, hej, hgf ▸ hei⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨heG, ⟨k, hkj, fun h => hej (h ▸ hek), hek⟩, hej⟩)
    · rintro ⟨j, hj, he⟩
      obtain ⟨heG, ⟨k, hk, hek⟩, hei⟩ := hpart j hj e he
      exact mem_filter.2 ⟨heG, ⟨k, T.mem_subtree_trans (T.mem_subtree_of_mem_children hj) hk,
        fun h => T.notMem_subtree_of_mem_children hj (h ▸ hk), hek⟩, hei⟩
  rw [heq, card_biUnion]
  · refine sum_congr rfl fun j hj => card_union_eq_card_add_card.2 ?_
    rw [disjoint_left]
    intro e he he'
    exact (mem_filter.1 he).2.2 ((T.mem_count_restrict_right_iff G col f j e).1 he').2.1
  · intro j₁ hj₁ j₂ hj₂ hne
    rw [Function.onFun, disjoint_left]
    intro e he₁ he₂
    obtain ⟨-, ⟨k₁, hk₁, hek₁⟩, hei⟩ := hpart j₁ hj₁ e he₁
    obtain ⟨-, ⟨k₂, hk₂, hek₂⟩, -⟩ := hpart j₂ hj₂ e he₂
    rw [mem_sym2_iff] at hek₁ hek₂ hei
    exact hei fun w hw => hv.mem_greenBag_of_mem_children hT hj₁ hj₂ hne hk₁ hk₂ (hek₁ w hw)
      (hek₂ w hw)

-- The edges green together strictly below `j` but not at `j` depend only on the colors at the
-- nodes of the subtree of `j`.
omit [Fintype V] in
theorem belowEdges_congr [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {col' : Fin (T.n + 1) → V → Color} {j : Fin (T.n + 1)}
    (hc : ∀ k ∈ T.subtree j, col k = col' k) :
    T.belowEdges G col j = T.belowEdges G col' j := by
  have hgb : ∀ k ∈ T.subtree j, T.greenBag col k = T.greenBag col' k := fun k hk => by
    simp [greenBag, hc k hk]
  unfold belowEdges
  refine filter_congr fun e _ => ?_
  rw [hgb j (T.mem_subtree_self j)]
  constructor
  · rintro ⟨⟨k, hk, hkj, he⟩, hj⟩
    exact ⟨⟨k, hk, hkj, hgb k hk ▸ he⟩, hj⟩
  · rintro ⟨⟨k, hk, hkj, he⟩, hj⟩
    exact ⟨⟨k, hk, hkj, (hgb k hk).symm ▸ he⟩, hj⟩

end Edges

/-! ### The recurrence -/

/-- **Cells satisfy their recurrence.** Let `T` be a rooted tree of bags whose bags containing
each vertex are connected, let `G` be a graph on the vertex type, let `tw'` be a natural number,
let `i` be a node and let `f` be a coloring of the bag of `i` with at most `tw' + 1` green
vertices. Then the cell `c(Xᵢ, f)` equals the maximum, over the assignment maps `m` of the
orange vertices of `f`, of the sum over the children `j` of `i` of the maximum, over the
colorings `f'` of the bag of `j` compatible with `f` and `m`, of `c(Yⱼ, f')` plus the number of
edges in `count f f'`.

Marchand, Ponty and Bulteau state this for a tree-decomposition `T` of `G`.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, Theorem 6 and its proof. -/
theorem cell_eq_recurrence [DecidableEq V] [Fintype V] (T : RootedBagTree V)
    (hT : T.IsConnectedOccurrences) (G : SimpleGraph V) [DecidableRel G.Adj] (tw' : ℕ)
    (i : Fin (T.n + 1)) (f : V → Color) (hf : f ∈ bagColorings (T.bag i))
    (hg : (greens f).card ≤ tw' + 1) :
    T.cell G tw' i f = T.recurrence G (T.cell G tw') i f := by
  classical
  apply le_antisymm
  · -- An admissible coloring of the subtree of `i` is counted by the recurrence, at the
    -- assignment map that (R4) at `i` chooses and at its own colorings of the children's bags.
    refine Finset.sup_le fun col hcol => ?_
    obtain ⟨hfi, hv, hgb⟩ := T.mem_cellColorings.1 hcol
    obtain ⟨h4, hch⟩ := isValidBelow_iff.1 hv
    let m : V → Fin (T.n + 1) := fun u =>
      if h : u ∈ T.bag i ∧ f u = .orange ∧ ∃ j ∈ T.childrenWith i u, col j u ≠ .red then
        h.2.2.choose else i
    have hm : m ∈ T.orangeMaps i f := by
      rw [orangeMaps, Fintype.mem_piFinset]
      intro u
      by_cases hc : u ∈ T.bag i ∧ f u = .orange ∧ (T.childrenWith i u).Nonempty
      · obtain ⟨j, hj, hjr, -⟩ := h4 u hc.1 ((hfi u hc.1).trans hc.2.1) hc.2.2
        have h : u ∈ T.bag i ∧ f u = .orange ∧ ∃ j ∈ T.childrenWith i u, col j u ≠ .red :=
          ⟨hc.1, hc.2.1, j, hj, hjr⟩
        simp only [hc, m, dite_eq_left h]
        exact h.2.2.choose_spec.1
      · have h : ¬(u ∈ T.bag i ∧ f u = .orange ∧ ∃ j ∈ T.childrenWith i u, col j u ≠ .red) :=
          fun h => hc ⟨h.1, h.2.1, h.2.2.choose, h.2.2.choose_spec.1⟩
        simp only [hc, ↓reduceIte, m, dite_eq_right h, mem_singleton]
    refine Finset.le_sup_of_le hm ?_
    rw [T.card_belowEdges_eq_sum hT G hv hf hfi]
    push_cast
    refine Finset.sum_le_sum fun j hj => ?_
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := hch j hj
    obtain ⟨hj0, hpj⟩ := T.mem_children_iff.1 hj
    have hji : j ≠ i := (T.lt_child_of_mem_children hj).ne'
    have hcj : T.restrict col j ∈ T.compatible i j f m := by
      rw [compatible, Fintype.mem_piFinset]
      intro u
      by_cases huj : u ∈ T.bag j
      swap
      · simp [allowedColors, restrict, huj]
      by_cases hui : u ∈ T.bag i
      swap
      · rcases h1 u huj (Or.inr (by rw [hpj]; exact hui)) with h | h <;>
          simp [allowedColors, restrict, huj, hui, h]
      have hcu : col i u = f u := hfi u hui
      have hup : u ∈ T.bag (T.parent j) := by rw [hpj]; exact hui
      by_cases hfg : f u = .green
      · rcases h2 hj0 u huj hup (by rw [hpj, hcu, hfg]) with h | h <;>
          simp [allowedColors, restrict, huj, hui, hfg, h]
      by_cases hfo : f u = .orange ∧ m u = j
      · -- `m u = j ≠ i`, so (R4) chose `j`, where `u` is not red.
        have h : u ∈ T.bag i ∧ f u = .orange ∧ ∃ j ∈ T.childrenWith i u, col j u ≠ .red := by
          by_contra h
          have : m u = i := by simp only [m, dite_eq_right h]
          exact hji (hfo.2.symm.trans this)
        have hmu : m u = h.2.2.choose := by simp only [m, dite_eq_left h]
        have hr : col j u ≠ .red := by
          have := h.2.2.choose_spec.2
          rwa [← hmu, hfo.2] at this
        have hog : col j u = .orange ∨ col j u = .green := by
          cases hc : col j u
          · exact Or.inr rfl
          · exact Or.inl rfl
          · exact absurd hc hr
        rcases hog with h' | h' <;> simp [allowedColors, restrict, huj, hui, hfo, h']
      · have hred : col j u = .red := by
          by_cases hfr : f u = .red
          · exact h3 hj0 u huj hup (by rw [hpj, hcu, hfr])
          · have hfo' : f u = .orange := by
              cases hfu : f u
              · exact absurd hfu hfg
              · rfl
              · exact absurd hfu hfr
            by_contra hr
            have hjw : j ∈ T.childrenWith i u := T.mem_childrenWith_iff.2 ⟨hj, huj⟩
            have h : u ∈ T.bag i ∧ f u = .orange ∧ ∃ j ∈ T.childrenWith i u, col j u ≠ .red :=
              ⟨hui, hfo', j, hjw, hr⟩
            have hmu : m u = h.2.2.choose := by simp only [m, dite_eq_left h]
            refine hfo ⟨hfo', ?_⟩
            rw [hmu]
            exact h4.eq_of_ne_red hui (hcu.trans hfo') h.2.2.choose_spec.1 hjw
              h.2.2.choose_spec.2 hr
        simp [allowedColors, restrict, huj, hui, hfg, hfo, hred]
    refine Finset.le_sup_of_le hcj ?_
    have hmem : col ∈ T.cellColorings tw' j (T.restrict col j) :=
      T.mem_cellColorings.2 ⟨fun v hv => by simp [restrict, hv],
        hv.mono (T.mem_subtree_of_mem_children hj), fun k hk =>
          hgb k (T.mem_subtree_trans (T.mem_subtree_of_mem_children hj) hk)⟩
    have hle := Finset.le_sup (f := fun c => ((T.belowEdges G c j).card : WithBot ℕ)) hmem
    exact add_le_add_left hle _
  · -- Compatible colorings of the children's bags, with best admissible colorings of their
    -- subtrees, glue to an admissible coloring of the subtree of `i`.
    refine Finset.sup_le fun m hm => ?_
    have hmc : ∀ u, u ∈ T.bag i → f u = .orange → (T.childrenWith i u).Nonempty →
        m u ∈ T.childrenWith i u := by
      intro u hu ho hne
      have := Fintype.mem_piFinset.1 hm u
      simpa [hu, ho, hne] using this
    have hne : ∀ j, (T.compatible i j f m).Nonempty := fun j => by
      rw [compatible, Fintype.piFinset_nonempty]
      intro u
      unfold allowedColors
      split_ifs <;> simp
    have hbest : ∀ j, ∃ f' ∈ T.compatible i j f m, ∀ f'' ∈ T.compatible i j f m,
        T.cell G tw' j f'' + ((count G f f'').card : WithBot ℕ) ≤
          T.cell G tw' j f' + ((count G f f').card : WithBot ℕ) :=
      fun j => exists_max_image _ _ (hne j)
    choose F hF hFmax using hbest
    have hsup : ∀ j, ((T.compatible i j f m).sup fun f' =>
        T.cell G tw' j f' + ((count G f f').card : WithBot ℕ)) =
          T.cell G tw' j (F j) + ((count G f (F j)).card : WithBot ℕ) := fun j =>
      le_antisymm (Finset.sup_le (hFmax j)) (Finset.le_sup (f := fun f' =>
        T.cell G tw' j f' + ((count G f f').card : WithBot ℕ)) (hF j))
    simp only [hsup]
    by_cases hbot : ∃ j ∈ T.children i, T.cell G tw' j (F j) = ⊥
    · obtain ⟨j, hj, hjb⟩ := hbot
      rw [WithBot.sum_eq_bot_iff.2 ⟨j, hj, by rw [hjb, WithBot.bot_add]⟩]
      exact bot_le
    have hC : ∀ j ∈ T.children i, ∃ c ∈ T.cellColorings tw' j (F j),
        T.cell G tw' j (F j) = ((T.belowEdges G c j).card : WithBot ℕ) := by
      intro j hj
      have hnonempty : (T.cellColorings tw' j (F j)).Nonempty := by
        by_contra h
        rw [not_nonempty_iff_eq_empty] at h
        exact hbot ⟨j, hj, by rw [cell, h, sup_empty]⟩
      obtain ⟨c, hc, hcmax⟩ := exists_max_image _
        (fun c => ((T.belowEdges G c j).card : WithBot ℕ)) hnonempty
      exact ⟨c, hc, le_antisymm (Finset.sup_le hcmax)
        (Finset.le_sup (f := fun c => ((T.belowEdges G c j).card : WithBot ℕ)) hc)⟩
    have : Nonempty (Fin (T.n + 1) → V → Color) := ⟨fun _ _ => .red⟩
    choose! C hC hCcell using hC
    let col : Fin (T.n + 1) → V → Color := fun k =>
      if h : ∃ j ∈ T.children i, k ∈ T.subtree j then C h.choose k else f
    have hcol_sub : ∀ j ∈ T.children i, ∀ k ∈ T.subtree j, col k = C j k := by
      intro j hj k hk
      have h : ∃ j ∈ T.children i, k ∈ T.subtree j := ⟨j, hj, hk⟩
      simp only [col, dite_eq_left h]
      rw [T.eq_of_mem_subtree_of_mem_children h.choose_spec.1 hj h.choose_spec.2 hk]
    have hcol_i : col i = f := by
      have h : ¬∃ j ∈ T.children i, i ∈ T.subtree j := fun ⟨j, hj, hij⟩ =>
        T.notMem_subtree_of_mem_children hj hij
      simp only [col, dite_eq_right h]
    have hcolF : ∀ j ∈ T.children i, ∀ v ∈ T.bag j, col j v = F j v := fun j hj v hv => by
      rw [hcol_sub j hj j (T.mem_subtree_self j)]
      exact (T.mem_cellColorings.1 (hC j hj)).1 v hv
    have hallowed : ∀ j v, F j v ∈ T.allowedColors i j f m v := fun j v =>
      Fintype.mem_piFinset.1 (hF j) v
    have hrestrict : ∀ j ∈ T.children i, T.restrict col j = F j := by
      intro j hj
      funext v
      by_cases hv : v ∈ T.bag j
      · simp [restrict, hv, hcolF j hj v hv]
      · have := hallowed j v
        simp only [allowedColors, hv, ↓reduceIte, mem_singleton] at this
        simp [restrict, hv, this]
    have hfi : ∀ v ∈ T.bag i, col i v = f v := fun v _ => by rw [hcol_i]
    have hvalid : T.IsValidBelow col i := by
      refine isValidBelow_iff.2 ⟨?_, fun j hj => ⟨?_, (T.mem_cellColorings.1 (hC j hj)).2.1.congr
        fun k hk => (hcol_sub j hj k hk).symm⟩⟩
      · intro v hv ho hex
        rw [hcol_i] at ho
        have hmv := hmc v hv ho (by obtain ⟨j, hj⟩ := hex; exact ⟨j, hj⟩)
        obtain ⟨hmv', hvm⟩ := T.mem_childrenWith_iff.1 hmv
        refine ⟨m v, hmv, ?_, fun j' hj' hne' => ?_⟩
        · have h' : F (m v) v = .orange ∨ F (m v) v = .green := by
            simpa [allowedColors, hvm, hv, ho] using hallowed (m v) v
          rw [hcolF (m v) hmv' v hvm]
          rcases h' with h | h <;> simp [h]
        · obtain ⟨hj'c, hvj'⟩ := T.mem_childrenWith_iff.1 hj'
          have := hallowed j' v
          rw [hcolF j' hj'c v hvj']
          have hne'' : m v ≠ j' := fun h => hne' h.symm
          simpa [allowedColors, hvj', hv, ho, hne''] using this
      · obtain ⟨hj0, hpj⟩ := T.mem_children_iff.1 hj
        refine ⟨fun v hvj hroot => ?_, fun _ v hvj hvp hg' => ?_, fun _ v hvj hvp hr => ?_⟩
        · have hvi : v ∉ T.bag i := by
            rcases hroot with h | h
            · exact absurd h hj0
            · rwa [hpj] at h
          have h' : F j v = .orange ∨ F j v = .green := by
            simpa [allowedColors, hvj, hvi] using hallowed j v
          rw [hcolF j hj v hvj]
          rcases h' with h | h <;> simp [h]
        · rw [hpj, hcol_i] at hg'
          rw [hpj] at hvp
          have := hallowed j v
          rw [hcolF j hj v hvj]
          simpa [allowedColors, hvj, hvp, hg'] using this
        · rw [hpj, hcol_i] at hr
          rw [hpj] at hvp
          have := hallowed j v
          rw [hcolF j hj v hvj]
          simpa [allowedColors, hvj, hvp, hr] using this
    have hmem : col ∈ T.cellColorings tw' i f := by
      refine T.mem_cellColorings.2 ⟨hfi, hvalid, fun k hk => ?_⟩
      by_cases hki : k = i
      · subst hki
        rw [← greens_eq_greenBag hf hfi]
        exact hg
      · obtain ⟨j, hj, hkj⟩ := T.exists_mem_children_of_mem_subtree hk hki
        have : T.greenBag col k = T.greenBag (C j) k := by simp [greenBag, hcol_sub j hj k hkj]
        rw [this]
        exact (T.mem_cellColorings.1 (hC j hj)).2.2 k hkj
    calc ∑ j ∈ T.children i, (T.cell G tw' j (F j) + ((count G f (F j)).card : WithBot ℕ))
        = ∑ j ∈ T.children i, ((T.belowEdges G col j).card +
            (count G f (T.restrict col j)).card : WithBot ℕ) := by
          refine sum_congr rfl fun j hj => ?_
          rw [hCcell j hj, hrestrict j hj,
            belowEdges_congr G fun k hk => (hcol_sub j hj k hk).symm]
      _ = ((T.belowEdges G col i).card : WithBot ℕ) := by
          rw [T.card_belowEdges_eq_sum hT G hvalid hf hfi]
          push_cast
          rfl
      _ ≤ T.cell G tw' i f :=
          Finset.le_sup (f := fun c => ((T.belowEdges G c i).card : WithBot ℕ)) hmem

end RootedBagTree

end Domains.Biology.ComputationalBiology.TreeDiet
