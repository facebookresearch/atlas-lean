/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Combinatorics.Enumerative.CollessIndex
public import MathlibExt.Combinatorics.Enumerative.PlaneTreeAddress
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The stairs2 index of a rooted binary tree

The stairs2 balance index of a rooted binary tree with $n$ leaves is $0$ when $n = 1$ and, for
$n \ge 2$, the sum over the internal vertices of the ratio of the smaller to the larger number of
leaves of the two subtrees below the vertex, divided by $n - 1$. A binary tree with $n$ leaves has
$n - 1$ internal vertices (`PlaneTree.card_internalNodes`), so the index is the mean of these
ratios (`stairs2Index_eq_sum_div_card`).

A rooted binary tree is given by a planar drawing (`PlaneTree`), whose leaves carry labels from an
arbitrary type and whose internal vertices are addressed by their paths from the root
(`PlaneTree.internalNodes`, `PlaneTree.subtreeAt`). The index depends neither on the labels nor on
the order of the children (`stairs2Index_relabel`, `stairs2Index_swap`), so it is an invariant of
unlabelled rooted binary trees with unordered children.

## Main results

- `stairs2Index`: the stairs2 index.
- `stairs2Index_node_of_le`: the root recursion, with the subtree with more leaves first;
  `stairs2Index_node` is the form without an ordering of the subtrees.
- `stairs2Index_eq_recursion_empty_right`: the root recursion formula also returns the index of a
  tree with at least two leaves when its second subtree is empty, counted with $0$ leaves and
  index $0$.
- `stairs2Index_mem_Ioc`: for $n \ge 2$, $0 < \mathrm{st}_2(T) \le 1$; `stairs2Index_le_one` bounds
  every tree.
- `stairs2Index_eq_one_iff_allLeavesAtDepth`: for $n = 2^k$ with $k \ge 1$, the index is $1$
  exactly when every leaf has depth $k$; such trees all have the same shape
  (`shape_eq_of_allLeavesAtDepth`). `stairs2Index_eq_one_iff` characterizes index $1$ for every
  $n$.
- `stairs2Index_of_card_leaves_eq_three`: every tree with three leaves has index $\tfrac34$; such
  a tree is a root joining a leaf and a cherry (`eq_of_card_leaves_eq_three`), with ratios $1$
  and $\tfrac12$.

## Implementation notes

The source also considers the empty tree, with index $0$, and lets the root recursion take an
empty second subtree. Planar drawings always have a leaf, so this convention is stated as the
identity `stairs2Index_eq_recursion_empty_right` for the trees with at least two leaves. The
equality case goes through the Colless index (`PlaneTree.collessIndex_eq_zero_iff`): a tree has
index $1$ exactly when it has at least two leaves and every internal vertex splits its leaves
evenly.

## References

- [B. Currie and K. Wicke, *On the maximum value of the stairs2 index*
  (Section 3)][currie2024stairs2]
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.Stairs2Index

open MathlibExt.Biology.Phylogenetics.TreeCount

variable {α β : Type*}

-- The balance ratio at the root of a planar tree: the smaller of the numbers of leaves of the two
-- subtrees below the root divided by the larger, and `0` for a single leaf.
@[nolint docBlame]
noncomputable def rootRatio : PlaneTree α → ℝ
  | .leaf _ => 0
  | .node l r => min (l.leaves.card : ℝ) r.leaves.card / max (l.leaves.card : ℝ) r.leaves.card

/-- **The stairs2 index of a rooted binary tree.** A rooted binary tree $T$ is a planar drawing: a
single leaf, or a root with a first and a second subtree, each again a planar drawing; its leaves
carry labels from an arbitrary type. Let $n$ be the number of leaves of $T$. For an internal vertex
$v$ of $T$ (a vertex with two children), let $n_{v_1}$ and $n_{v_2}$ be the numbers of leaves of
the two subtrees of $T$ rooted at the children of $v$. The stairs2 index of $T$ is
$\mathrm{st}_2(T) = 0$ if $n = 1$, and

$$\mathrm{st}_2(T) = \frac{1}{n - 1} \sum_{v}
\frac{\min\{n_{v_1}, n_{v_2}\}}{\max\{n_{v_1}, n_{v_2}\}}$$

if $n \ge 2$, where $v$ runs over the internal vertices of $T$.

Source: [B. Currie and K. Wicke, *On the maximum value of the stairs2 index* (Section 3,
Definition 1)][currie2024stairs2], stated there for rooted binary trees up to isomorphism, with
the value $0$ also for the empty tree. -/
noncomputable def stairs2Index (t : PlaneTree α) : ℝ :=
  if t.leaves.card ≤ 1 then 0
  else (∑ p ∈ t.internalNodes, ((t.subtreeAt p).map rootRatio).getD 0) / ((t.leaves.card : ℝ) - 1)

/-! ### The sum of the ratios -/

-- The sum of the balance ratios over the internal vertices.
private noncomputable def ratioSum (t : PlaneTree α) : ℝ :=
  ∑ p ∈ t.internalNodes, ((t.subtreeAt p).map rootRatio).getD 0

private theorem card_leaves_pos (t : PlaneTree α) : 0 < t.leaves.card :=
  Multiset.card_pos.2 (PlaneTree.leaves_ne_zero t)

private theorem rootRatio_node_pos (l r : PlaneTree α) : 0 < rootRatio (.node l r) := by
  have hl : (0 : ℝ) < l.leaves.card := by exact_mod_cast card_leaves_pos l
  have hr : (0 : ℝ) < r.leaves.card := by exact_mod_cast card_leaves_pos r
  exact div_pos (lt_min hl hr) (lt_max_of_lt_left hl)

private theorem rootRatio_le_one (t : PlaneTree α) : rootRatio t ≤ 1 := by
  cases t with
  | leaf a => simp [rootRatio]
  | node l r =>
    have hl : (0 : ℝ) < l.leaves.card := by exact_mod_cast card_leaves_pos l
    exact (div_le_one (lt_max_of_lt_left hl)).2 min_le_max

private theorem ratioSum_leaf (a : α) : ratioSum (.leaf a) = 0 := by
  simp [ratioSum, PlaneTree.internalNodes]

private theorem ratioSum_node (l r : PlaneTree α) :
    ratioSum (.node l r) = rootRatio (.node l r) + ratioSum l + ratioSum r := by
  have hdisj : Disjoint (l.internalNodes.image (false :: ·))
      (r.internalNodes.image (true :: ·)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q, -, h⟩ := Finset.mem_image.1 hy
    simp at h
  have hnil : ([] : List Bool) ∉
      l.internalNodes.image (false :: ·) ∪ r.internalNodes.image (true :: ·) := by
    simp
  unfold ratioSum
  rw [PlaneTree.internalNodes, Finset.sum_insert hnil, Finset.sum_union hdisj,
    Finset.sum_image List.cons_injective.injOn, Finset.sum_image List.cons_injective.injOn]
  simp only [PlaneTree.subtreeAt, Option.map_some, Option.getD_some]
  ring

private theorem ratioSum_nonneg (t : PlaneTree α) : 0 ≤ ratioSum t := by
  induction t with
  | leaf a => rw [ratioSum_leaf]
  | node l r hl hr =>
    rw [ratioSum_node]
    have := rootRatio_node_pos l r
    linarith

-- The sum has one term per internal vertex, each at most one.
private theorem ratioSum_add_one_le (t : PlaneTree α) :
    ratioSum t + 1 ≤ t.leaves.card := by
  induction t with
  | leaf a => simp [ratioSum_leaf, PlaneTree.leaves]
  | node l r hl hr =>
    rw [ratioSum_node]
    have := rootRatio_le_one (.node l r)
    simp only [PlaneTree.leaves, Multiset.card_add, Nat.cast_add]
    linarith

private theorem stairs2Index_eq_ratioSum_div (t : PlaneTree α) (ht : 2 ≤ t.leaves.card) :
    stairs2Index t = ratioSum t / ((t.leaves.card : ℝ) - 1) := by
  rw [stairs2Index, ite_eq_right (by omega)]
  rfl

-- The sum of the ratios is the index times the number of internal vertices.
private theorem ratioSum_eq_mul (t : PlaneTree α) :
    ratioSum t = ((t.leaves.card : ℝ) - 1) * stairs2Index t := by
  cases t with
  | leaf a => simp [ratioSum_leaf, stairs2Index, PlaneTree.leaves]
  | node l r =>
    have hl := card_leaves_pos l
    have hr := card_leaves_pos r
    have h2 : 2 ≤ (PlaneTree.node l r).leaves.card := by
      simp only [PlaneTree.leaves, Multiset.card_add]
      omega
    have h1 : ((PlaneTree.node l r).leaves.card : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (PlaneTree.node l r).leaves.card := by exact_mod_cast h2
      linarith
    rw [stairs2Index_eq_ratioSum_div _ h2, mul_div_cancel₀ _ h1]

/-! ### Basic values and invariance -/

@[simp] theorem stairs2Index_leaf (a : α) : stairs2Index (.leaf a) = 0 := by
  simp [stairs2Index, PlaneTree.leaves]

-- For at least two leaves, the index is the mean of the ratios over the internal vertices.
theorem stairs2Index_eq_sum_div_card (t : PlaneTree α) (ht : 2 ≤ t.leaves.card) :
    stairs2Index t =
      (∑ p ∈ t.internalNodes, ((t.subtreeAt p).map rootRatio).getD 0) / t.internalNodes.card := by
  rw [stairs2Index, ite_eq_right (by omega), PlaneTree.card_internalNodes, Nat.cast_sub (by omega),
    Nat.cast_one]

-- The index of a tree does not depend on its leaf labels.
theorem stairs2Index_relabel (f : α → β) (t : PlaneTree α) :
    stairs2Index (t.relabel f) = stairs2Index t := by
  have hsum : ∀ s : PlaneTree α, ratioSum (s.relabel f) = ratioSum s := by
    intro s
    induction s with
    | leaf a => simp [PlaneTree.relabel, ratioSum_leaf]
    | node l r hl hr =>
      simp only [PlaneTree.relabel, ratioSum_node, hl, hr, rootRatio, PlaneTree.leaves_relabel,
        Multiset.card_map]
  have hcard : (t.relabel f).leaves.card = t.leaves.card := by simp
  by_cases ht : t.leaves.card ≤ 1
  · rw [stairs2Index, stairs2Index, ite_eq_left ht, ite_eq_left (hcard ▸ ht)]
  · rw [stairs2Index_eq_ratioSum_div _ (by omega), stairs2Index_eq_ratioSum_div _ (by omega), hsum,
      hcard]

-- Exchanging the two children of any internal vertex preserves the index.
theorem stairs2Index_swap {s t : PlaneTree α} (h : PlaneTree.Swap s t) :
    stairs2Index s = stairs2Index t := by
  have hsum : ratioSum s = ratioSum t := by
    induction h with
    | root l r => simp only [ratioSum_node, rootRatio, min_comm, max_comm]; ring
    | left r h ih => simp only [ratioSum_node, rootRatio, swap_leaves h, ih]
    | right l h ih => simp only [ratioSum_node, rootRatio, swap_leaves h, ih]
  have hcard : s.leaves.card = t.leaves.card := by rw [swap_leaves h]
  by_cases hs : s.leaves.card ≤ 1
  · rw [stairs2Index, stairs2Index, ite_eq_left hs, ite_eq_left (hcard ▸ hs)]
  · rw [stairs2Index_eq_ratioSum_div _ (by omega), stairs2Index_eq_ratioSum_div _ (by omega), hsum,
      hcard]

/-! ### The root recursion -/

-- The root recursion, with the root's ratio written with a minimum and a maximum.
theorem stairs2Index_node (l r : PlaneTree α) :
    stairs2Index (.node l r) =
      (((l.leaves.card : ℝ) - 1) * stairs2Index l + ((r.leaves.card : ℝ) - 1) * stairs2Index r +
        min (l.leaves.card : ℝ) r.leaves.card / max (l.leaves.card : ℝ) r.leaves.card) /
        ((l.leaves.card : ℝ) + r.leaves.card - 1) := by
  have hl := card_leaves_pos l
  have hr := card_leaves_pos r
  have h2 : 2 ≤ (PlaneTree.node l r).leaves.card := by
    simp only [PlaneTree.leaves, Multiset.card_add]
    omega
  rw [stairs2Index_eq_ratioSum_div _ h2, ratioSum_node, ratioSum_eq_mul l, ratioSum_eq_mul r]
  simp only [rootRatio, PlaneTree.leaves, Multiset.card_add, Nat.cast_add]
  ring

/-- **Root recursion of the stairs2 index.** Let $T$ be a rooted binary tree whose root has the
first subtree $T_1$, with $n_1$ leaves, and the second subtree $T_2$, with $n_2$ leaves, where
$n_1 \ge n_2$. Then

$$\mathrm{st}_2(T) = \frac{(n_1 - 1)\,\mathrm{st}_2(T_1) + (n_2 - 1)\,\mathrm{st}_2(T_2) +
n_2/n_1}{n_1 + n_2 - 1}.$$

Here a rooted binary tree is a planar drawing with labelled leaves, and $\mathrm{st}_2$ is the
stairs2 index: $0$ for a single leaf and, for a tree with $m \ge 2$ leaves, $\frac{1}{m - 1}$ times
the sum, over the internal vertices, of the ratio of the smaller to the larger number of leaves of
the two subtrees rooted at the children of the vertex.

Source: [B. Currie and K. Wicke, *On the maximum value of the stairs2 index* (Section 3,
Lemma 1)][currie2024stairs2], stated there for rooted binary trees up to isomorphism. -/
theorem stairs2Index_node_of_le (l r : PlaneTree α) (h : r.leaves.card ≤ l.leaves.card) :
    stairs2Index (.node l r) =
      (((l.leaves.card : ℝ) - 1) * stairs2Index l + ((r.leaves.card : ℝ) - 1) * stairs2Index r +
        (r.leaves.card : ℝ) / l.leaves.card) / ((l.leaves.card : ℝ) + r.leaves.card - 1) := by
  have h' : (r.leaves.card : ℝ) ≤ l.leaves.card := by exact_mod_cast h
  rw [stairs2Index_node, min_eq_right h', max_eq_left h']

/-- **Root recursion of the stairs2 index with an empty subtree.** Let $T$ be a rooted binary tree
with $n \ge 2$ leaves. The root recursion formula, applied with $T_1 = T$, $n_1 = n$ and an empty
second subtree $T_2$, counted with $n_2 = 0$ leaves and $\mathrm{st}_2(T_2) = 0$, returns
$\mathrm{st}_2(T)$:

$$\mathrm{st}_2(T) = \frac{(n - 1)\,\mathrm{st}_2(T) + (0 - 1) \cdot 0 + 0/n}{n + 0 - 1}.$$

Here a rooted binary tree is a planar drawing with labelled leaves, and $\mathrm{st}_2$ is the
stairs2 index: $0$ for a single leaf and, for a tree with $m \ge 2$ leaves, $\frac{1}{m - 1}$ times
the sum, over the internal vertices, of the ratio of the smaller to the larger number of leaves of
the two subtrees rooted at the children of the vertex.

Source: [B. Currie and K. Wicke, *On the maximum value of the stairs2 index* (Section 3,
Remark 1)][currie2024stairs2]. -/
theorem stairs2Index_eq_recursion_empty_right (t : PlaneTree α) (ht : 2 ≤ t.leaves.card) :
    stairs2Index t =
      (((t.leaves.card : ℝ) - 1) * stairs2Index t + ((0 : ℝ) - 1) * 0 + 0 / (t.leaves.card : ℝ)) /
        ((t.leaves.card : ℝ) + 0 - 1) := by
  have h1 : (t.leaves.card : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ t.leaves.card := by exact_mod_cast ht
    linarith
  rw [zero_div, mul_zero, add_zero, add_zero, add_zero, mul_div_cancel_left₀ _ h1]

/-! ### Bounds -/

theorem stairs2Index_nonneg (t : PlaneTree α) : 0 ≤ stairs2Index t := by
  by_cases ht : t.leaves.card ≤ 1
  · rw [stairs2Index, ite_eq_left ht]
  · rw [stairs2Index_eq_ratioSum_div _ (by omega)]
    have : (2 : ℝ) ≤ t.leaves.card := by exact_mod_cast (show 2 ≤ t.leaves.card by omega)
    exact div_nonneg (ratioSum_nonneg t) (by linarith)

-- The index of every tree, the one-leaf tree included, is at most one.
theorem stairs2Index_le_one (t : PlaneTree α) : stairs2Index t ≤ 1 := by
  by_cases ht : t.leaves.card ≤ 1
  · rw [stairs2Index, ite_eq_left ht]
    exact zero_le_one
  · rw [stairs2Index_eq_ratioSum_div _ (by omega)]
    have : (2 : ℝ) ≤ t.leaves.card := by exact_mod_cast (show 2 ≤ t.leaves.card by omega)
    rw [div_le_one (by linarith)]
    linarith [ratioSum_add_one_le t]

theorem stairs2Index_pos (t : PlaneTree α) (ht : 2 ≤ t.leaves.card) : 0 < stairs2Index t := by
  cases t with
  | leaf a => simp [PlaneTree.leaves] at ht
  | node l r =>
    rw [stairs2Index_eq_ratioSum_div _ ht, ratioSum_node]
    have : (2 : ℝ) ≤ (PlaneTree.node l r).leaves.card := by exact_mod_cast ht
    have := rootRatio_node_pos l r
    have := ratioSum_nonneg l
    have := ratioSum_nonneg r
    exact div_pos (by linarith) (by linarith)

/-- **The stairs2 index lies in the half-open unit interval.** For every rooted binary tree $T$
with $n \ge 2$ leaves, $0 < \mathrm{st}_2(T) \le 1$. Here a rooted binary tree is a planar drawing
with labelled leaves, and $\mathrm{st}_2(T)$ is the stairs2 index: $\frac{1}{n - 1}$ times the sum,
over the internal vertices of $T$, of the ratio of the smaller to the larger number of leaves of the
two subtrees rooted at the children of the vertex.

Source: [B. Currie and K. Wicke, *On the maximum value of the stairs2 index* (Section 3,
Proposition 1)][currie2024stairs2] for the upper bound, stated there for rooted binary trees up to
isomorphism; the lower bound is derived here. -/
theorem stairs2Index_mem_Ioc (t : PlaneTree α) (ht : 2 ≤ t.leaves.card) :
    stairs2Index t ∈ Set.Ioc 0 1 :=
  ⟨stairs2Index_pos t ht, stairs2Index_le_one t⟩

/-! ### The trees of index one -/

-- A ratio is one exactly when the two leaf counts agree.
private theorem rootRatio_node_eq_one_iff (l r : PlaneTree α) :
    rootRatio (.node l r) = 1 ↔ l.leaves.card = r.leaves.card := by
  have hl : (0 : ℝ) < l.leaves.card := by exact_mod_cast card_leaves_pos l
  rw [rootRatio, div_eq_one_iff_eq (lt_max_of_lt_left hl).ne']
  constructor
  · intro h
    rcases le_total (l.leaves.card : ℝ) r.leaves.card with h' | h'
    · rw [min_eq_left h', max_eq_right h'] at h
      exact_mod_cast h
    · rw [min_eq_right h', max_eq_left h'] at h
      exact_mod_cast h.symm
  · intro h
    rw [h, min_self, max_self]

-- The sum of the ratios is maximal exactly when every internal vertex splits its leaves evenly.
private theorem ratioSum_add_one_eq_iff (t : PlaneTree α) :
    ratioSum t + 1 = t.leaves.card ↔ t.collessIndex = 0 := by
  induction t with
  | leaf a => simp [ratioSum_leaf, PlaneTree.leaves]
  | node l r hl hr =>
    have hl' := ratioSum_add_one_le l
    have hr' := ratioSum_add_one_le r
    have hroot := rootRatio_le_one (.node l r)
    have hdist : Nat.dist l.leaves.card r.leaves.card = 0 ↔ rootRatio (.node l r) = 1 := by
      rw [rootRatio_node_eq_one_iff]
      exact ⟨Nat.eq_of_dist_eq_zero, Nat.dist_eq_zero⟩
    rw [ratioSum_node, PlaneTree.collessIndex_node, Nat.add_eq_zero_iff, Nat.add_eq_zero_iff,
      ← hl, ← hr, hdist]
    simp only [PlaneTree.leaves, Multiset.card_add, Nat.cast_add]
    constructor
    · intro h
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
    · rintro ⟨⟨h1, h2⟩, h3⟩
      linarith

-- The index of a tree is one exactly when all of its leaves have the same depth `k ≥ 1`.
theorem stairs2Index_eq_one_iff (t : PlaneTree α) :
    stairs2Index t = 1 ↔ ∃ k, 0 < k ∧ t.AllLeavesAtDepth k := by
  have hcolless : stairs2Index t = 1 ↔ 2 ≤ t.leaves.card ∧ t.collessIndex = 0 := by
    by_cases ht : t.leaves.card ≤ 1
    · rw [stairs2Index, ite_eq_left ht]
      exact ⟨fun h => absurd h zero_ne_one, fun h => absurd h.1 (by omega)⟩
    · have h2 : (2 : ℝ) ≤ t.leaves.card := by exact_mod_cast (show 2 ≤ t.leaves.card by omega)
      rw [stairs2Index_eq_ratioSum_div _ (by omega), div_eq_one_iff_eq (by linarith),
        ← ratioSum_add_one_eq_iff]
      constructor
      · intro h
        exact ⟨by omega, by linarith⟩
      · intro h
        linarith [h.2]
  rw [hcolless, PlaneTree.collessIndex_eq_zero_iff]
  constructor
  · rintro ⟨h2, k, hk⟩
    refine ⟨k, Nat.pos_of_ne_zero ?_, hk⟩
    rintro rfl
    rw [hk.card_leaves] at h2
    simp at h2
  · rintro ⟨k, hk0, hk⟩
    refine ⟨?_, k, hk⟩
    rw [hk.card_leaves]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk0

/-- **The fully balanced trees are the trees of stairs2 index one.** Let $T$ be a rooted binary
tree with $n = 2^k$ leaves, where $k \ge 1$. Then $\mathrm{st}_2(T) = 1$ if and only if every leaf
of $T$ has depth $k$, that is, lies $k$ edges below the root ($T$ is fully balanced of height $k$).
Here a rooted binary tree is a planar drawing with labelled leaves, and $\mathrm{st}_2(T)$ is the
stairs2 index: $\frac{1}{n - 1}$ times the sum, over the internal vertices of $T$, of the ratio of
the smaller to the larger number of leaves of the two subtrees rooted at the children of the
vertex.

Source: [B. Currie and K. Wicke, *On the maximum value of the stairs2 index* (Section 3,
Proposition 1)][currie2024stairs2], stated there for rooted binary trees up to isomorphism. -/
theorem stairs2Index_eq_one_iff_allLeavesAtDepth (t : PlaneTree α) {k : ℕ}
    (hn : t.leaves.card = 2 ^ k) (hk : 0 < k) :
    stairs2Index t = 1 ↔ t.AllLeavesAtDepth k := by
  rw [stairs2Index_eq_one_iff]
  constructor
  · rintro ⟨j, -, hj⟩
    have hjk : j = k := Nat.pow_right_injective (le_refl 2) (hj.card_leaves.symm.trans hn)
    exact hjk ▸ hj
  · exact fun h => ⟨k, hk, h⟩

-- All trees whose leaves have the same depth `k` have the same shape: the fully balanced tree of
-- height `k` is unique up to the leaf labels.
theorem shape_eq_of_allLeavesAtDepth {s : PlaneTree α} {t : PlaneTree β} {k : ℕ}
    (hs : s.AllLeavesAtDepth k) (ht : t.AllLeavesAtDepth k) : s.shape = t.shape := by
  induction hs generalizing t with
  | leaf a =>
    cases ht with
    | leaf b => rfl
  | node hl hr ihl ihr =>
    cases ht with
    | node hl' hr' => simp only [PlaneTree.shape, ihl hl', ihr hr']

/-! ### Three leaves -/

-- A tree with one leaf is a leaf.
private theorem eq_leaf_of_card_leaves_eq_one {t : PlaneTree α} (h : t.leaves.card = 1) :
    ∃ a, t = .leaf a := by
  cases t with
  | leaf a => exact ⟨a, rfl⟩
  | node l r =>
    have := card_leaves_pos l
    have := card_leaves_pos r
    simp only [PlaneTree.leaves, Multiset.card_add] at h
    omega

-- A tree with two leaves is a cherry.
private theorem eq_cherry_of_card_leaves_eq_two {t : PlaneTree α} (h : t.leaves.card = 2) :
    ∃ a b, t = .node (.leaf a) (.leaf b) := by
  cases t with
  | leaf a => simp [PlaneTree.leaves] at h
  | node l r =>
    have hl := card_leaves_pos l
    have hr := card_leaves_pos r
    simp only [PlaneTree.leaves, Multiset.card_add] at h
    obtain ⟨a, rfl⟩ := eq_leaf_of_card_leaves_eq_one (t := l) (by omega)
    obtain ⟨b, rfl⟩ := eq_leaf_of_card_leaves_eq_one (t := r) (by omega)
    exact ⟨a, b, rfl⟩

-- A tree with three leaves is a root joining a leaf and a cherry, in one of the two orders.
theorem eq_of_card_leaves_eq_three {t : PlaneTree α} (h : t.leaves.card = 3) :
    ∃ a b c, t = .node (.leaf a) (.node (.leaf b) (.leaf c)) ∨
      t = .node (.node (.leaf a) (.leaf b)) (.leaf c) := by
  cases t with
  | leaf a => simp [PlaneTree.leaves] at h
  | node l r =>
    have hl := card_leaves_pos l
    have hr := card_leaves_pos r
    simp only [PlaneTree.leaves, Multiset.card_add] at h
    rcases (show l.leaves.card = 1 ∨ l.leaves.card = 2 by omega) with hl1 | hl2
    · obtain ⟨a, rfl⟩ := eq_leaf_of_card_leaves_eq_one hl1
      obtain ⟨b, c, rfl⟩ := eq_cherry_of_card_leaves_eq_two (t := r) (by omega)
      exact ⟨a, b, c, Or.inl rfl⟩
    · obtain ⟨a, b, rfl⟩ := eq_cherry_of_card_leaves_eq_two hl2
      obtain ⟨c, rfl⟩ := eq_leaf_of_card_leaves_eq_one (t := r) (by omega)
      exact ⟨a, b, c, Or.inr rfl⟩

-- The ratios at the two internal vertices of a tree with three leaves are `1 / 2` at the root and
-- `1` at the root of the cherry.
theorem ratios_of_card_leaves_eq_three {t : PlaneTree α} (h : t.leaves.card = 3) :
    t.internalNodes.val.map (fun p => ((t.subtreeAt p).map rootRatio).getD 0) = {1 / 2, 1} := by
  obtain ⟨a, b, c, rfl | rfl⟩ := eq_of_card_leaves_eq_three h <;>
    simp [PlaneTree.internalNodes, PlaneTree.subtreeAt, rootRatio, PlaneTree.leaves]

/-- **The stairs2 index of a three-leaf tree.** For every rooted binary tree $T$ with three leaves,
$\mathrm{st}_2(T) = \frac34$. Here a rooted binary tree is a planar drawing with labelled leaves,
and $\mathrm{st}_2(T)$ is the stairs2 index of $T$: $\frac12$ times the sum, over the internal
vertices of $T$, of the ratio of the smaller to the larger number of leaves of the two subtrees
rooted at the children of the vertex.

Source: derived here from the definition in [B. Currie and K. Wicke, *On the maximum value of the
stairs2 index* (Section 3, Definition 1)][currie2024stairs2]. -/
theorem stairs2Index_of_card_leaves_eq_three (t : PlaneTree α) (h : t.leaves.card = 3) :
    stairs2Index t = 3 / 4 := by
  obtain ⟨a, b, c, rfl | rfl⟩ := eq_of_card_leaves_eq_three h <;>
    simp [stairs2Index_node, PlaneTree.leaves] <;> norm_num

end Domains.Biology.Phylogenetics.Stairs2Index
