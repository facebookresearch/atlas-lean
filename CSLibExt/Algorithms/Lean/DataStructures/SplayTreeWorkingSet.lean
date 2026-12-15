/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.SplayTree.Amortized
public import CSLibExt.Algorithms.Lean.DataStructures.SplayTreeLocality
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Working-set theorem for splay trees

Splaying a binary search tree with $n$ keys successively at keys $x_0, \dots, x_{m-1}$ costs in
total $O(n \log n + m + \sum_j \log t_j)$, where $t_j$ is the working-set number of the $j$-th
access (`SplayTree.workingSetNumber`), with explicit constants.

## Main results

* `SplayTree.working_set`: the theorem.

## Implementation notes

The keys get recency ranks by move-to-front: at first by key order, and each access moves its key
to rank $0$ and the keys ranked before it one place back. Before access $j$, a key of rank $r$ has
weight $1/(r + 1)^2$. The ranks of the keys are $0, \dots, n - 1$ in some order, so the total
weight is at most $\sum_{k \ge 1} 1/k^2 \le 2$, and `SplayTree.amortized_cost_le_weighted` bounds
access $j$ by $4 + 6 \log_2 (r_j(x_j) + 1)$ plus the drop of the potential. After the splay, $x_j$
is at the root, the new ranks only lower the weights of the other keys, and the total weight stays
the same, so the change of weights does not increase the potential. For a key accessed before,
$r_j(x_j) + 1$ is its working-set number; at a first access the rank is below $n$, and there are at
most $n$ first accesses.

## References

* [D. D. Sleator and R. E. Tarjan, *Self-adjusting binary search trees* (§2, Theorem 4 and its
  proof, pp. 659–660)][sleator1985self]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.SplayTree

open BinarySearchTree

variable {α : Type*} [LinearOrder α]

-- Move-to-front recency ranks: at first the number of smaller keys; access `j` moves `xs j` to
-- rank `0` and the keys ranked before it one place back.
private def mtfRank (keys : Finset α) (xs : ℕ → α) : ℕ → α → ℕ
  | 0, y => (keys.filter (· < y)).card
  | j + 1, y =>
    if y = xs j then 0
    else if mtfRank keys xs j y < mtfRank keys xs j (xs j) then mtfRank keys xs j y + 1
    else mtfRank keys xs j y

private theorem mtfRank_succ (keys : Finset α) (xs : ℕ → α) (j : ℕ) (y : α) :
    mtfRank keys xs (j + 1) y =
      if y = xs j then 0
      else if mtfRank keys xs j y < mtfRank keys xs j (xs j) then mtfRank keys xs j y + 1
      else mtfRank keys xs j y := rfl

-- Up to time `m`, the ranks of the keys are distinct and below the number of keys.
private theorem mtfRank_lt_injOn {keys : Finset α} {xs : ℕ → α} {m : ℕ}
    (hmem : ∀ j < m, xs j ∈ keys) :
    ∀ j ≤ m, (∀ y ∈ keys, mtfRank keys xs j y < keys.card) ∧
      Set.InjOn (mtfRank keys xs j) keys := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun y hy => Finset.card_lt_card (Finset.filter_ssubset.2 ⟨y, hy, lt_irrefl y⟩), ?_⟩
    have key : ∀ y ∈ keys, ∀ z, y < z →
        (keys.filter (· < y)).card < (keys.filter (· < z)).card := by
      intro y hy z h
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun a ha => ?_) |>.2 ⟨y, ?_, ?_⟩)
      · simp only [Finset.mem_filter] at ha ⊢
        exact ⟨ha.1, ha.2.trans h⟩
      · simp only [Finset.mem_filter]
        exact ⟨hy, h⟩
      · simp
    intro y hy z hz h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact absurd h (ne_of_lt (key y hy z hlt))
    · exact absurd h (ne_of_gt (key z hz y hlt))
  | succ j ih =>
    intro hj
    obtain ⟨hlt, hinj⟩ := ih (by omega)
    have hx : xs j ∈ keys := hmem j (by omega)
    have hxlt := hlt _ hx
    refine ⟨fun y hy => ?_, fun y hy z hz h => ?_⟩
    · rw [mtfRank_succ]
      split_ifs
      · omega
      · omega
      · exact hlt y hy
    · by_contra hne
      have hyz : mtfRank keys xs j y ≠ mtfRank keys xs j z := fun h2 => hne (hinj hy hz h2)
      rw [mtfRank_succ, mtfRank_succ] at h
      by_cases h1 : y = xs j <;> by_cases h2 : z = xs j
      · exact hne (h1.trans h2.symm)
      · have : mtfRank keys xs j z ≠ mtfRank keys xs j (xs j) := fun h3 => h2 (hinj hz hx h3)
        rw [ite_eq_left h1, ite_eq_right h2] at h
        split_ifs at h
        omega
      · have : mtfRank keys xs j y ≠ mtfRank keys xs j (xs j) := fun h3 => h1 (hinj hy hx h3)
        rw [ite_eq_right h1, ite_eq_left h2] at h
        split_ifs at h
        omega
      · have : mtfRank keys xs j y ≠ mtfRank keys xs j (xs j) := fun h3 => h1 (hinj hy hx h3)
        have : mtfRank keys xs j z ≠ mtfRank keys xs j (xs j) := fun h3 => h2 (hinj hz hx h3)
        rw [ite_eq_right h1, ite_eq_right h2] at h
        split_ifs at h <;> omega

-- Since the last access to `xs j'` before time `j`, the keys ranked before it are the keys
-- accessed in between, and their number is its rank.
private theorem mtfRank_window {keys : Finset α} {xs : ℕ → α} {m j' : ℕ}
    (hmem : ∀ j < m, xs j ∈ keys) :
    ∀ j, j' < j → j ≤ m → (∀ i, j' < i → i < j → xs i ≠ xs j') →
      mtfRank keys xs j (xs j') = ((Finset.Ioo j' j).image xs).card ∧
        ∀ y ∈ keys, (mtfRank keys xs j y < mtfRank keys xs j (xs j') ↔
          y ∈ (Finset.Ioo j' j).image xs) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro _ _
    have h0 : mtfRank keys xs (j' + 1) (xs j') = 0 := by rw [mtfRank_succ, ite_eq_left rfl]
    have hE : Finset.Ioo j' (j' + 1) = ∅ := by
      ext i
      simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]
      omega
    rw [h0, hE, Finset.image_empty, Finset.card_empty]
    exact ⟨rfl, fun y _ => by simp⟩
  | succ j hj ih =>
    intro hjm hnot
    obtain ⟨hrx, hset⟩ := ih (by omega) (fun i h1 h2 => hnot i h1 (by omega))
    have hzx : xs j ≠ xs j' := hnot j (by omega) (by omega)
    obtain ⟨-, hinj⟩ := mtfRank_lt_injOn hmem j (by omega)
    have hxk : xs j' ∈ keys := hmem j' (by omega)
    have hzk : xs j ∈ keys := hmem j (by omega)
    have hrzx : mtfRank keys xs j (xs j) ≠ mtfRank keys xs j (xs j') :=
      fun h => hzx (hinj hzk hxk h)
    have hK' : (Finset.Ioo j' (j + 1)).image xs =
        Insert.insert (xs j) ((Finset.Ioo j' j).image xs) := by
      rw [← Finset.image_insert]
      congr 1
      ext i
      simp only [Finset.mem_insert, Finset.mem_Ioo]
      omega
    have hxK : xs j' ∉ (Finset.Ioo j' j).image xs := by
      rw [Finset.mem_image]
      rintro ⟨i, hi, hix⟩
      rw [Finset.mem_Ioo] at hi
      exact hnot i hi.1 (by omega) hix
    -- Keys other than `xs j` keep their order and move back by one if ranked before `xs j`.
    have hother : ∀ y, y ≠ xs j → mtfRank keys xs (j + 1) y =
        if mtfRank keys xs j y < mtfRank keys xs j (xs j) then mtfRank keys xs j y + 1
        else mtfRank keys xs j y := fun y hy => by rw [mtfRank_succ, ite_eq_right hy]
    have hz0 : mtfRank keys xs (j + 1) (xs j) = 0 := by rw [mtfRank_succ, ite_eq_left rfl]
    have hx' := hother (xs j') hzx.symm
    rw [hK']
    by_cases hzK : xs j ∈ (Finset.Ioo j' j).image xs
    · have hzlt := (hset (xs j) hzk).2 hzK
      rw [Finset.insert_eq_of_mem hzK]
      refine ⟨by rw [hx', ite_eq_right (by omega), hrx], fun y hy => ?_⟩
      by_cases hyz : y = xs j
      · rw [hyz, hz0, hx', ite_eq_right (by omega)]
        exact ⟨fun _ => hzK, fun _ => by omega⟩
      · have hy' := hother y hyz
        by_cases hyx : y = xs j'
        · rw [hyx]
          exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h hxK⟩
        · have hry : mtfRank keys xs j y ≠ mtfRank keys xs j (xs j) := fun h => hyz (hinj hy hzk h)
          have hryx : mtfRank keys xs j y ≠ mtfRank keys xs j (xs j') :=
            fun h => hyx (hinj hy hxk h)
          rw [← hset y hy, hy', hx']
          constructor <;> intro h <;> split_ifs at h ⊢ <;> omega
    · have hzge : ¬ mtfRank keys xs j (xs j) < mtfRank keys xs j (xs j') :=
        fun h => hzK ((hset (xs j) hzk).1 h)
      refine ⟨by rw [hx', ite_eq_left (by omega), hrx, Finset.card_insert_of_notMem hzK], ?_⟩
      intro y hy
      by_cases hyz : y = xs j
      · rw [hyz, hz0, hx', ite_eq_left (by omega)]
        exact ⟨fun _ => Finset.mem_insert_self _ _, fun _ => by omega⟩
      · have hy' := hother y hyz
        rw [Finset.mem_insert, or_iff_right hyz]
        by_cases hyx : y = xs j'
        · rw [hyx]
          exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h hxK⟩
        · have hry : mtfRank keys xs j y ≠ mtfRank keys xs j (xs j) := fun h => hyz (hinj hy hzk h)
          have hryx : mtfRank keys xs j y ≠ mtfRank keys xs j (xs j') :=
            fun h => hyx (hinj hy hxk h)
          rw [← hset y hy, hy', hx']
          constructor <;> intro h <;> split_ifs at h ⊢ <;> omega

-- Read back from time `j - 1`, the accesses before the next access to `x = g j'` are those after
-- time `j'`.
private theorem toFinset_takeWhile_reverse (g : ℕ → α) {x : α} {j' : ℕ} (hx : g j' = x) :
    ∀ j, j' < j → (∀ i, j' < i → i < j → g i ≠ x) →
      (((List.range j).map g).reverse.takeWhile fun y => decide (y ≠ x)).toFinset =
        (Finset.Ioo j' j).image g := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro _
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.takeWhile_cons, hx]
    have hE : Finset.Ioo j' (j' + 1) = ∅ := by
      ext i
      simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]
      omega
    simp [hE]
  | succ j hj ih =>
    intro hnot
    have hgj : g j ≠ x := hnot j (by omega) (by omega)
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.reverse_append,
      List.reverse_singleton, List.singleton_append,
      List.takeWhile_cons_of_pos (by simpa using hgj), List.toFinset_cons,
      ih (fun i h1 h2 => hnot i h1 (by omega)), ← Finset.image_insert]
    congr 1
    ext i
    simp only [Finset.mem_insert, Finset.mem_Ioo]
    omega

-- The working-set number of access `j`, as the keys accessed since the last access to `xs j`.
private theorem workingSetNumber_range_map (xs : ℕ → α) {m j : ℕ} (hj : j < m) :
    workingSetNumber ((List.range m).map xs) ⟨j, by simpa using hj⟩ =
      (Insert.insert (xs j) (((List.range j).map xs).reverse.takeWhile
        fun y => decide (y ≠ xs j)).toFinset).card := by
  simp only [workingSetNumber, List.getElem_map, List.getElem_range, List.toFinset_cons,
    ← List.map_take, List.take_range, Nat.min_eq_left hj.le]

-- With the ranks of the keys distinct and below their number, summing over the keys a function of
-- the rank sums it over `0, …, n - 1`.
omit [LinearOrder α] in
private theorem sum_comp_eq_sum_range {keys : Finset α} {r : α → ℕ}
    (hlt : ∀ y ∈ keys, r y < keys.card) (hinj : Set.InjOn r keys) (f : ℕ → ℝ) :
    ∑ y ∈ keys, f (r y) = ∑ k ∈ Finset.range keys.card, f k := by
  have himg : keys.image r = Finset.range keys.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hk
      exact Finset.mem_range.2 (hlt y hy)
    · rw [Finset.card_range, Finset.card_image_of_injOn hinj]
  rw [← himg, Finset.sum_image hinj]

-- `∑_{k < N} 1 / (k + 1) ^ 2 ≤ 2`, from Mathlib's `sum_Ioo_inv_sq_le`.
private theorem sum_range_inv_sq_le_two (N : ℕ) :
    ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) ^ 2 ≤ 2 := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (N + 1)
  have e : Finset.Ioo 0 (N + 1) = (Finset.range N).map (addRightEmbedding 1) := by
    ext i
    simp only [Finset.mem_Ioo, Finset.mem_map, Finset.mem_range, addRightEmbedding_apply]
    constructor
    · intro hi
      exact ⟨i - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [e, Finset.sum_map] at h
  simpa [one_div] using h

omit [LinearOrder α] in
private theorem mem_node {x k : α} {l r : BinaryTree α} :
    x ∈ BinaryTree.node k l r ↔ x ∈ l ∨ x = k ∨ x ∈ r :=
  Iff.rfl

-- Lowering the weights of the keys of a tree lowers its weight.
omit [LinearOrder α] in
private theorem weight_mono {w w' : α → ℝ} :
    ∀ T : BinaryTree α, (∀ y ∈ T, w' y ≤ w y) → weight w' T ≤ weight w T
  | .nil, _ => le_rfl
  | .node k l r, h => by
    have hl := weight_mono l fun y hy => h y (mem_node.2 (Or.inl hy))
    have hr := weight_mono r fun y hy => h y (mem_node.2 (Or.inr (Or.inr hy)))
    have hk := h k (mem_node.2 (Or.inr (Or.inl rfl)))
    simp only [weight]
    linarith

-- Lowering the weights of the keys of a tree lowers its potential.
omit [LinearOrder α] in
private theorem potentialW_mono {w w' : α → ℝ} (hw' : ∀ a, 0 < w' a) :
    ∀ T : BinaryTree α, (∀ y ∈ T, w' y ≤ w y) → potentialW w' T ≤ potentialW w T
  | .nil, _ => le_rfl
  | .node k l r, h => by
    have hl := potentialW_mono hw' l fun y hy => h y (mem_node.2 (Or.inl hy))
    have hr := potentialW_mono hw' r fun y hy => h y (mem_node.2 (Or.inr (Or.inr hy)))
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (weight_node_pos hw' k l r)
      (weight_mono _ h)
    simp only [potentialW]
    linarith

-- Changing the weights of a search tree with root `x` so that the total stays the same and only
-- `x` may gain does not increase its potential.
private theorem potentialW_reassign {w w' : α → ℝ} (hw' : ∀ a, 0 < w' a) {x : α}
    {l r : BinaryTree α} (hord : Ordered (BinaryTree.node x l r))
    (hW : weight w' (.node x l r) = weight w (.node x l r)) (hle : ∀ y, y ≠ x → w' y ≤ w y) :
    potentialW w' (.node x l r) ≤ potentialW w (.node x l r) := by
  obtain ⟨-, -, hlx, hxr⟩ := hord
  have hl := potentialW_mono hw' l fun y hy =>
    hle y (ne_of_lt ((all_iff_forall_mem.mp hlx) y hy))
  have hr := potentialW_mono hw' r fun y hy =>
    hle y (ne_of_gt ((all_iff_forall_mem.mp hxr) y hy))
  simp only [potentialW]
  rw [hW]
  linarith

/-- **Working-set theorem for splay trees.** Let $t$ be a binary search tree with $n$ keys of a
linearly ordered type, and let $x_0, \dots, x_{m-1}$ be keys of $t$. Splay $t$ successively at
$x_0, \dots, x_{m-1}$, and let the cost of each splay be the number of rotations it performs, or $1$
if it performs none. For each $j$, let $k_j$ be the working-set number of access $j$: the number of
distinct keys among $x_{i+1}, \dots, x_j$, where $i < j$ is the latest index with $x_i = x_j$, or
among $x_0, \dots, x_j$ if there is none. Then the total cost of the $m$ splays is at most

$$
9\, n \log_2 n + 5\, m + 6 \sum_{j=0}^{m-1} \log_2 k_j.
$$

For $m = 0$ the sums are empty.

Source: [D. D. Sleator and R. E. Tarjan, *Self-adjusting binary search trees* (§2, Theorem 4,
pp. 659–660)][sleator1985self], stated there as the bound
$O(n \log n + m + \sum_j \log(t(j) + 1))$ with $t(j) = k_j - 1$; the constants are derived here. -/
theorem working_set (xs : ℕ → α) {t : BinaryTree α} (hord : Ordered t) (m : ℕ)
    (hmem : ∀ j < m, xs j ∈ t) :
    (∑ j ∈ Finset.range m, (cost (xs j) (splayRun xs t j) : ℝ)) ≤
      9 * t.numNodes * Real.logb 2 t.numNodes + 5 * m +
        6 * ((List.ofFn (workingSetNumber ((List.range m).map xs))).map
          fun k : ℕ => Real.logb 2 (k : ℝ)).sum := by
  classical
  set keys := (inorder t).toFinset with hkeys
  have hnd : (inorder t).Nodup := (ordered_inorder hord).imp fun h => ne_of_lt h
  have hn : t.numNodes = keys.card := by
    rw [numNodes_eq_length_inorder, hkeys, List.toFinset_card_of_nodup hnd]
  have hmemK : ∀ j < m, xs j ∈ keys := fun j hj =>
    List.mem_toFinset.2 (mem_inorder.2 (hmem j hj))
  have hinv := mtfRank_lt_injOn hmemK
  set w : ℕ → α → ℝ := fun j y => 1 / ((mtfRank keys xs j y : ℝ) + 1) ^ 2 with hw_def
  have hw : ∀ j a, 0 < w j a := fun j a => by positivity
  have hlogw : ∀ j y, Real.logb 2 (w j y) = -(2 * Real.logb 2 ((mtfRank keys xs j y : ℝ) + 1)) := by
    intro j y
    simp only [hw_def]
    rw [one_div, Real.logb_inv, Real.logb_pow]
    push_cast
    ring
  set S := ∑ k ∈ Finset.range keys.card, 1 / ((k : ℝ) + 1) ^ 2 with hS
  have hS2 : S ≤ 2 := sum_range_inv_sq_le_two _
  -- Before access `j ≤ m`, every tree with the keys of `t` has total weight `S`.
  have hweight : ∀ j ≤ m, ∀ T : BinaryTree α, inorder T = inorder t → weight (w j) T = S := by
    intro j hj T hT
    rw [weight_eq_sum_inorder, hT, ← List.sum_toFinset _ hnd]
    exact sum_comp_eq_sum_range (hinv j hj).1 (hinv j hj).2 fun k => 1 / ((k : ℝ) + 1) ^ 2
  have hlogS : 0 < keys.card → Real.logb 2 S ≤ 1 := fun h => by
    have hSpos : 0 < S :=
      Finset.sum_pos (fun k _ => by positivity) (Finset.nonempty_range_iff.2 (by omega))
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hSpos hS2
    rwa [Real.logb_self_eq_one (by norm_num)] at this
  have hmemRun : ∀ j < m, xs j ∈ splayRun xs t j := fun j hj => by
    rw [← mem_inorder, inorder_splayRun, mem_inorder]
    exact hmem j hj
  -- After access `j`, changing to the weights before access `j + 1` does not increase the
  -- potential.
  have hre : ∀ j < m, potentialW (w (j + 1)) (splayRun xs t (j + 1)) ≤
      potentialW (w j) (splayRun xs t (j + 1)) := by
    intro j hj
    obtain ⟨l, r, hroot⟩ := root_splay_of_mem (ordered_splayRun xs hord j) (hmemRun j hj)
    have hrun : splayRun xs t (j + 1) = .node (xs j) l r := hroot
    have hord' : Ordered (BinaryTree.node (xs j) l r) := by
      rw [← hrun]
      exact ordered_splayRun xs hord (j + 1)
    have hT : inorder (BinaryTree.node (xs j) l r) = inorder t := by
      rw [← hrun]
      exact inorder_splayRun xs t (j + 1)
    rw [hrun]
    refine potentialW_reassign (hw (j + 1)) hord' ?_ fun y hy => ?_
    · rw [hweight (j + 1) hj _ hT, hweight j (by omega) _ hT]
    · have hle : mtfRank keys xs j y ≤ mtfRank keys xs (j + 1) y := by
        rw [mtfRank_succ, ite_eq_right hy]
        split_ifs <;> omega
      have hle' : (mtfRank keys xs j y : ℝ) ≤ (mtfRank keys xs (j + 1) y : ℝ) := by
        exact_mod_cast hle
      simp only [hw_def]
      apply one_div_le_one_div_of_le (by positivity)
      have : (0 : ℝ) ≤ (mtfRank keys xs j y : ℝ) := Nat.cast_nonneg _
      nlinarith
  -- Each access costs at most `4 + 6 log₂ (rank + 1)` plus the drop of the potential.
  have hstep : ∀ j < m, PotentialMethod.amortizedCost
      (fun p : ℕ × BinaryTree α => potentialW (w p.1) p.2) (fun j => (j, splayRun xs t j))
      (fun j => (cost (xs j) (splayRun xs t j) : ℝ)) j ≤
        4 + 6 * Real.logb 2 ((mtfRank keys xs j (xs j) : ℝ) + 1) := by
    intro j hj
    have h := amortized_cost_le_weighted (hw j) (ordered_splayRun xs hord j) (hmemRun j hj)
    rw [hweight j hj.le _ (inorder_splayRun xs t j), hlogw] at h
    have := hlogS (Finset.card_pos.2 ⟨xs j, hmemK j hj⟩)
    have := hre j hj
    simp only [PotentialMethod.amortizedCost]
    change (cost (xs j) (splayRun xs t j) : ℝ) + potentialW (w (j + 1)) (splayRun xs t (j + 1)) -
      potentialW (w j) (splayRun xs t j) ≤ _
    have e : splayRun xs t (j + 1) = splay (xs j) (splayRun xs t j) := rfl
    rw [e] at this ⊢
    linarith
  have htel := PotentialMethod.sum_cost_le_of_amortizedCost_le
    (fun p : ℕ × BinaryTree α => potentialW (w p.1) p.2) (fun j => (j, splayRun xs t j))
    (fun j => (cost (xs j) (splayRun xs t j) : ℝ))
    (fun j => 4 + 6 * Real.logb 2 ((mtfRank keys xs j (xs j) : ℝ) + 1)) m hstep
  simp only at htel
  -- The potential at the start is at most `n`.
  have h0 : potentialW (w 0) (splayRun xs t 0) ≤ keys.card := by
    have h := potentialW_le_card_mul (hw 0) (splayRun xs t 0)
    rw [hweight 0 (Nat.zero_le _) _ (inorder_splayRun xs t 0), numNodes_splayRun, hn] at h
    rcases Nat.eq_zero_or_pos keys.card with hk | hk
    · rw [hk] at h ⊢
      simpa using h
    · exact h.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (hlogS hk))
  -- The potential at the end is at least `-2 n log₂ n`.
  have hfin : -(2 * (keys.card : ℝ) * Real.logb 2 keys.card) ≤
      potentialW (w m) (splayRun xs t m) := by
    have h1 := sum_logb_le_potentialW (hw m) (splayRun xs t m)
    rw [inorder_splayRun, ← List.sum_toFinset _ hnd] at h1
    have h2 : ∀ y ∈ keys, -(2 * Real.logb 2 keys.card) ≤ Real.logb 2 (w m y) := by
      intro y hy
      rw [hlogw]
      have : (mtfRank keys xs m y : ℝ) + 1 ≤ keys.card := by
        exact_mod_cast (hinv m le_rfl).1 y hy
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) this
      linarith
    have h3 := Finset.sum_le_sum h2
    rw [Finset.sum_const, nsmul_eq_mul] at h3
    linarith
  -- The working-set numbers.
  have hlen : ((List.range m).map xs).length = m := by simp
  set ws : ℕ → ℝ := fun j => if h : j < ((List.range m).map xs).length then
    Real.logb 2 (workingSetNumber ((List.range m).map xs) ⟨j, h⟩ : ℝ) else 0 with hws
  have hG : ((List.ofFn (workingSetNumber ((List.range m).map xs))).map
      fun k : ℕ => Real.logb 2 (k : ℝ)).sum = ∑ j ∈ Finset.range m, ws j := by
    rw [List.map_ofFn, List.sum_ofFn]
    conv_rhs => rw [← hlen]
    rw [← Fin.sum_univ_eq_sum_range ws]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hws, Function.comp_apply, i.isLt, ↓reduceDIte, Fin.eta]
  -- At access `j`, the rank plus one is the working-set number, or at most `n` at a first access.
  have hwsn : ∀ j < m, Real.logb 2 ((mtfRank keys xs j (xs j) : ℝ) + 1) ≤
      ws j + if xs j ∉ (Finset.range j).image xs then Real.logb 2 keys.card else 0 := by
    intro j hj
    have hjL : j < ((List.range m).map xs).length := by omega
    have hwsj : ws j = Real.logb 2 (workingSetNumber ((List.range m).map xs) ⟨j, hjL⟩ : ℝ) := by
      simp only [hws, hjL, ↓reduceDIte]
    rw [hwsj, workingSetNumber_range_map xs hj]
    by_cases hprev : xs j ∈ (Finset.range j).image xs
    · rw [ite_eq_right (not_not.2 hprev), add_zero]
      set P := (Finset.range j).filter fun i => xs i = xs j
      have hPne : P.Nonempty := by
        obtain ⟨i, hi, hix⟩ := Finset.mem_image.1 hprev
        exact ⟨i, Finset.mem_filter.2 ⟨hi, hix⟩⟩
      have hj'P : P.max' hPne < j ∧ xs (P.max' hPne) = xs j := by
        have h := Finset.mem_filter.1 (Finset.max'_mem P hPne)
        exact ⟨Finset.mem_range.1 h.1, h.2⟩
      have hlast : ∀ i, P.max' hPne < i → i < j → xs i ≠ xs j := by
        intro i h1 h2 h3
        have := Finset.le_max' P i (Finset.mem_filter.2 ⟨Finset.mem_range.2 h2, h3⟩)
        omega
      have hwin := mtfRank_window (j' := P.max' hPne) hmemK j hj'P.1 hj.le
        fun i h1 h2 => by rw [hj'P.2]; exact hlast i h1 h2
      rw [hj'P.2] at hwin
      rw [toFinset_takeWhile_reverse xs hj'P.2 j hj'P.1 hlast]
      have hxK : xs j ∉ (Finset.Ioo (P.max' hPne) j).image xs := by
        rw [Finset.mem_image]
        rintro ⟨i, hi, hix⟩
        rw [Finset.mem_Ioo] at hi
        exact hlast i hi.1 hi.2 hix
      rw [Finset.card_insert_of_notMem hxK, ← hwin.1]
      push_cast
      exact le_rfl
    · rw [ite_eq_left hprev]
      have h1 : (mtfRank keys xs j (xs j) : ℝ) + 1 ≤ keys.card := by
        exact_mod_cast (hinv j hj.le).1 (xs j) (hmemK j hj)
      have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
      have h3 : (1 : ℝ) ≤ ((Insert.insert (xs j) (((List.range j).map xs).reverse.takeWhile
          fun y => decide (y ≠ xs j)).toFinset).card : ℝ) := by
        exact_mod_cast Finset.card_pos.2 ⟨xs j, Finset.mem_insert_self _ _⟩
      have h4 := Real.logb_nonneg (b := 2) (by norm_num) h3
      linarith
  -- At most `n` accesses are first accesses.
  have hF : ((Finset.range m).filter fun j => xs j ∉ (Finset.range j).image xs).card ≤
      keys.card := by
    refine Finset.card_le_card_of_injOn xs (fun j hj => ?_) fun j₁ hj₁ j₂ hj₂ h => ?_
    · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
      exact Finset.mem_coe.2 (hmemK j hj.1)
    · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hj₂.2 (Finset.mem_image.2 ⟨j₁, Finset.mem_range.2 hlt, h⟩)
      · exact hj₁.2 (Finset.mem_image.2 ⟨j₂, Finset.mem_range.2 hlt, h.symm⟩)
  have hlogn : 0 ≤ Real.logb 2 (keys.card : ℝ) := by
    rcases Nat.eq_zero_or_pos keys.card with hk | hk
    · simp [hk]
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hk)
  have hsumr : ∑ j ∈ Finset.range m, Real.logb 2 ((mtfRank keys xs j (xs j) : ℝ) + 1) ≤
      ∑ j ∈ Finset.range m, ws j + keys.card * Real.logb 2 keys.card := by
    have h1 := Finset.sum_le_sum fun j hj => hwsn j (Finset.mem_range.1 hj)
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (((Finset.range m).filter fun j => xs j ∉ (Finset.range j).image xs).card : ℝ) *
        Real.logb 2 keys.card ≤ keys.card * Real.logb 2 keys.card :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hF) hlogn
    linarith
  -- Collect the terms.
  rw [hG, hn]
  have hsum4 : ∑ j ∈ Finset.range m, (4 + 6 * Real.logb 2 ((mtfRank keys xs j (xs j) : ℝ) + 1)) =
      4 * m + 6 * ∑ j ∈ Finset.range m, Real.logb 2 ((mtfRank keys xs j (xs j) : ℝ) + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.mul_sum]
    ring
  rw [hsum4] at htel
  change _ ≤ _ + potentialW (w 0) (splayRun xs t 0) - potentialW (w m) (splayRun xs t m) at htel
  have hnlog : 0 ≤ (keys.card : ℝ) * Real.logb 2 keys.card :=
    mul_nonneg (Nat.cast_nonneg _) hlogn
  -- `n ≤ n log₂ n + m`, except when `m = 0`, where the total cost is `0`.
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp only [Finset.range_zero, Finset.sum_empty, CharP.cast_eq_zero, mul_zero, add_zero]
    nlinarith
  have hk : 0 < keys.card := Finset.card_pos.2 ⟨xs 0, hmemK 0 hm⟩
  have habs : (keys.card : ℝ) ≤ keys.card * Real.logb 2 keys.card + m := by
    rcases le_or_gt 2 keys.card with h2 | h2
    · have h1 : (1 : ℝ) ≤ Real.logb 2 keys.card := by
        rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast h2)
      have : (keys.card : ℝ) ≤ keys.card * Real.logb 2 keys.card := by
        nlinarith [(Nat.cast_nonneg keys.card : (0 : ℝ) ≤ keys.card)]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      linarith
    · have : (keys.card : ℝ) ≤ m := by exact_mod_cast (show keys.card ≤ m by omega)
      linarith
  nlinarith

end Cslib.Algorithms.Lean.SplayTree
