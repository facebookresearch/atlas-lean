/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Range

/-!
# Finite binary trees

A finite rooted binary tree describes a partition of Cantor space `ℕ → Bool` into finitely many
cones: the address of a leaf is the word of directions from the root to it (`false` for left,
`true` for right). This file defines these trees, the addresses of their leaves in lexicographic
order, the operation of splitting a leaf into a caret, right vines, complete trees, refinement and
least common refinements.

## Main definitions

* `ThompsonV.PrefixTree`: finite rooted binary trees.
* `ThompsonV.PrefixTree.leaves`: the addresses of the leaves, from left to right.
* `ThompsonV.PrefixTree.split T i`: the tree `T` with its `i`-th leaf replaced by a caret.
* `ThompsonV.PrefixTree.vine c`: the right vine with `c + 1` leaves.
* `ThompsonV.PrefixTree.full d`: the complete binary tree of depth `d`.
* `ThompsonV.PrefixTree.Refines`, `ThompsonV.PrefixTree.join`: refinement of trees and the least
  common refinement of two trees.
* `ThompsonV.PrefixTree.SplitReach`: reachability by a finite sequence of leaf splits.

## Main results

* `ThompsonV.PrefixTree.leaves_split`: the leaves of `T.split i`.
* `ThompsonV.PrefixTree.split_inj`, `ThompsonV.PrefixTree.split_eq_split_succ`: a tree arises
  from at most one tree by splitting a given leaf, and two different splittings producing the same
  tree commute.
* `ThompsonV.PrefixTree.SplitReach.of_refines`: every refinement of a tree is reached from it by
  leaf splits.
-/

@[expose] public section

namespace ThompsonV

/-- A finite rooted binary tree: either a single leaf or a node with a left and a right
subtree. -/
inductive PrefixTree
  /-- The tree with a single leaf. -/
  | leaf
  /-- The tree with left subtree `l` and right subtree `r`. -/
  | node (l r : PrefixTree)
  deriving DecidableEq

namespace PrefixTree

/-- The number of leaves of a tree. -/
def size : PrefixTree → ℕ
  | leaf => 1
  | node l r => l.size + r.size

/-- The addresses of the leaves of a tree in lexicographic (left-to-right) order. The address of
a leaf is the list of directions from the root to it, `false` for left and `true` for right. -/
def leaves : PrefixTree → List (List Bool)
  | leaf => [[]]
  | node l r => l.leaves.map (false :: ·) ++ r.leaves.map (true :: ·)

@[simp] theorem size_leaf : leaf.size = 1 := rfl

@[simp] theorem size_node (l r : PrefixTree) : (node l r).size = l.size + r.size := rfl

@[simp] theorem leaves_leaf : leaf.leaves = [[]] := rfl

@[simp] theorem leaves_node (l r : PrefixTree) :
    (node l r).leaves = l.leaves.map (false :: ·) ++ r.leaves.map (true :: ·) := rfl

/-- A tree has as many leaves as leaf addresses. -/
@[simp] theorem length_leaves (T : PrefixTree) : T.leaves.length = T.size := by
  induction T with
  | leaf => rfl
  | node l r ihl ihr => simp [ihl, ihr]

/-- Every tree has a leaf. -/
theorem size_pos (T : PrefixTree) : 0 < T.size := by
  induction T with
  | leaf => simp
  | node l r ihl ihr => simp; omega

/-- The only tree with one leaf is `leaf`. -/
theorem size_eq_one {T : PrefixTree} : T.size = 1 ↔ T = leaf := by
  cases T with
  | leaf => simp
  | node l r => have := l.size_pos; have := r.size_pos; simp; omega

/-- The leaf addresses of a tree are distinct. -/
theorem leaves_nodup (T : PrefixTree) : T.leaves.Nodup := by
  induction T with
  | leaf => simp
  | node l r ihl ihr =>
    rw [leaves_node, List.nodup_append]
    refine ⟨ihl.map fun _ _ h => List.cons_injective h, ihr.map fun _ _ h => List.cons_injective h,
      ?_⟩
    simp

/-- No leaf address of a tree is a prefix of another one. -/
theorem leaves_pairwise (T : PrefixTree) :
    T.leaves.Pairwise fun v w => ¬v <+: w ∧ ¬w <+: v := by
  induction T with
  | leaf => simp
  | node l r ihl ihr =>
    rw [leaves_node, List.pairwise_append, List.pairwise_map, List.pairwise_map]
    refine ⟨ihl.imp ?_, ihr.imp ?_, ?_⟩
    · intro v w; simp
    · intro v w; simp
    · simp [List.cons_prefix_cons]

/-! ### Splitting a leaf -/

/-- Split the `i`-th leaf of `T` (counted from the left, starting at `0`) into a caret, that is,
replace it by a node with two leaves. If `T` has at most `i` leaves, `T` is unchanged. -/
def split : PrefixTree → ℕ → PrefixTree
  | leaf, 0 => node leaf leaf
  | leaf, _ + 1 => leaf
  | node l r, i => if i < l.size then node (l.split i) r else node l (r.split (i - l.size))

@[simp] theorem split_leaf_zero : leaf.split 0 = node leaf leaf := rfl

theorem split_node_of_lt {l r : PrefixTree} {i : ℕ} (h : i < l.size) :
    (node l r).split i = node (l.split i) r := by
  simp [split, h]

theorem split_node_of_le {l r : PrefixTree} {i : ℕ} (h : l.size ≤ i) :
    (node l r).split i = node l (r.split (i - l.size)) := by
  simp [split, Nat.not_lt.2 h]

/-- Splitting a nonexistent leaf does nothing. -/
theorem split_of_size_le {T : PrefixTree} {i : ℕ} (h : T.size ≤ i) : T.split i = T := by
  induction T generalizing i with
  | leaf => cases i with
    | zero => simp at h
    | succ i => rfl
  | node l r ihl ihr =>
    simp only [size_node] at h
    rw [split_node_of_le (by omega), ihr (by omega)]

/-- Splitting a leaf adds one leaf. -/
theorem size_split {T : PrefixTree} {i : ℕ} (h : i < T.size) : (T.split i).size = T.size + 1 := by
  induction T generalizing i with
  | leaf => obtain rfl : i = 0 := by simpa using h
            rfl
  | node l r ihl ihr =>
    simp only [size_node] at h
    by_cases hi : i < l.size
    · rw [split_node_of_lt hi, size_node, size_node, ihl hi]; omega
    · rw [split_node_of_le (by omega), size_node, size_node, ihr (by omega)]; omega

theorem split_ne_leaf {T : PrefixTree} {i : ℕ} (h : i < T.size) : T.split i ≠ leaf := by
  intro e
  have := size_split h
  rw [e, size_leaf] at this
  have := T.size_pos
  omega

/-- Splitting the `i`-th leaf, with address `w`, replaces `w` by `w ++ [false], w ++ [true]` in
the list of leaf addresses. -/
theorem leaves_split {T : PrefixTree} {i : ℕ} (h : i < T.size) :
    (T.split i).leaves = T.leaves.take i ++
      [T.leaves[i]'(by simpa using h) ++ [false], T.leaves[i]'(by simpa using h) ++ [true]] ++
      T.leaves.drop (i + 1) := by
  induction T generalizing i with
  | leaf => obtain rfl : i = 0 := by simpa using h
            rfl
  | node l r ihl ihr =>
    simp only [size_node] at h
    by_cases hi : i < l.size
    · have hl : i < (l.leaves.map (false :: ·)).length := by simpa using hi
      rw [split_node_of_lt hi, leaves_node, ihl hi]
      simp only [leaves_node, List.getElem_append_left hl,
        List.take_append_of_le_length hl.le, List.drop_append_of_le_length hl,
        List.map_append, List.map_take, List.map_drop, List.getElem_map]
      simp
    · obtain ⟨j, rfl⟩ : ∃ j, i = l.size + j := ⟨i - l.size, by omega⟩
      rw [split_node_of_le (by omega), leaves_node, Nat.add_sub_cancel_left, ihr (by omega)]
      have hl : l.size ≤ l.size + j := by omega
      simp [List.take_append, List.drop_append, List.take_of_length_le, hl,
        List.drop_of_length_le, Nat.add_assoc]

/-- A tree arises from at most one tree by splitting its `i`-th leaf. -/
theorem split_inj {S S' : PrefixTree} {i : ℕ} (h : S.split i = S'.split i) (hi : i < S.size)
    (hi' : i < S'.size) : S = S' := by
  induction S generalizing S' i with
  | leaf =>
    obtain rfl : i = 0 := by simpa using hi
    have := congrArg size h
    rw [size_split hi, size_split hi'] at this
    exact (size_eq_one.1 (by simp at this; omega)).symm
  | node a b iha ihb =>
    cases S' with
    | leaf =>
      obtain rfl : i = 0 := by simpa using hi'
      have := congrArg size h
      rw [size_split hi, size_split hi'] at this
      exact size_eq_one.1 (by simp at this ⊢; omega)
    | node c d =>
      simp only [size_node] at hi hi'
      by_cases ha : i < a.size <;> by_cases hc : i < c.size
      · rw [split_node_of_lt ha, split_node_of_lt hc, node.injEq] at h
        rw [iha h.1 ha hc, h.2]
      · rw [split_node_of_lt ha, split_node_of_le (by omega), node.injEq] at h
        have := size_split ha
        rw [h.1] at this
        omega
      · rw [split_node_of_le (by omega), split_node_of_lt hc, node.injEq] at h
        have := size_split hc
        rw [← h.1] at this
        omega
      · rw [split_node_of_le (by omega), split_node_of_le (by omega), node.injEq] at h
        obtain ⟨rfl, h2⟩ := h
        rw [ihb h2 (by omega) (by omega)]

/-- If splitting leaf `i` of `S` and leaf `j + 1 > i` of `S'` give the same tree, then the two
carets are disjoint, `i < j`, and both `S` and `S'` arise from a common tree `R` by splitting
the other leaf. -/
theorem split_eq_split_succ {S S' : PrefixTree} {i j : ℕ} (h : S.split i = S'.split (j + 1))
    (hi : i < S.size) (hj : j + 1 < S'.size) (hij : i ≤ j) :
    i < j ∧ ∃ R : PrefixTree, i < R.size ∧ j < R.size ∧ S = R.split j ∧ S' = R.split i := by
  induction S generalizing S' i j with
  | leaf =>
    have := congrArg size h
    rw [size_split hi, size_split hj] at this
    simp at this
    omega
  | node a b iha ihb =>
    cases S' with
    | leaf => simp at hj
    | node c d =>
      simp only [size_node] at hi hj
      by_cases ha : i < a.size
      · rw [split_node_of_lt ha] at h
        by_cases hc : j + 1 < c.size
        · rw [split_node_of_lt hc, node.injEq] at h
          obtain ⟨h1, rfl⟩ := h
          obtain ⟨hlt, R, hiR, hjR, rfl, rfl⟩ := iha h1 ha hc hij
          refine ⟨hlt, node R b, by simp; omega, by simp; omega, ?_, ?_⟩
          · rw [split_node_of_lt hjR]
          · rw [split_node_of_lt hiR]
        · rw [split_node_of_le (by omega), node.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [size_split ha] at hc hj
          refine ⟨by omega, node a d, by simp; omega, by simp; omega, ?_, ?_⟩
          · rw [split_node_of_le (by omega), size_split ha,
              show j + 1 - (a.size + 1) = j - a.size by omega]
          · rw [split_node_of_lt ha]
      · rw [split_node_of_le (by omega)] at h
        by_cases hc : j + 1 < c.size
        · rw [split_node_of_lt hc, node.injEq] at h
          have := size_split hc
          rw [← h.1] at this
          omega
        · rw [split_node_of_le (by omega), node.injEq] at h
          obtain ⟨rfl, h2⟩ := h
          rw [show j + 1 - a.size = (j - a.size) + 1 by omega] at h2
          obtain ⟨hlt, R, hiR, hjR, rfl, rfl⟩ := ihb h2 (by omega) (by omega) (by omega)
          refine ⟨by omega, node a R, by simp; omega, by simp; omega, ?_, ?_⟩
          · rw [split_node_of_le (by omega)]
          · rw [split_node_of_le (by omega)]

/-! ### Right vines and complete trees -/

/-- The right vine with `c + 1` leaves, whose leaf addresses are `0, 10, …, 1ᶜ⁻¹0, 1ᶜ`. -/
def vine : ℕ → PrefixTree
  | 0 => leaf
  | c + 1 => node leaf (vine c)

@[simp] theorem vine_zero : vine 0 = leaf := rfl

@[simp] theorem vine_succ (c : ℕ) : vine (c + 1) = node leaf (vine c) := rfl

/-- The right vine `vine c` has `c + 1` leaves. -/
@[simp] theorem size_vine (c : ℕ) : (vine c).size = c + 1 := by
  induction c with
  | zero => rfl
  | succ c ih => simp [ih]; omega

/-- Splitting the last leaf of a right vine gives the next right vine. -/
theorem split_vine_last (c : ℕ) : (vine c).split c = vine (c + 1) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [vine_succ, split_node_of_le (by simp), size_leaf, Nat.add_sub_cancel, ih]; rfl

/-- The right vine `vine (c + 1)` arises from a tree by splitting a leaf only as `vine c` split at
its last leaf. -/
theorem eq_vine_of_split_eq {S : PrefixTree} {j c : ℕ} (h : S.split j = vine (c + 1))
    (hj : j < S.size) :
    j = c ∧ S = vine c := by
  induction c generalizing S j with
  | zero =>
    have := congrArg size h
    rw [size_split hj, size_vine] at this
    obtain rfl := size_eq_one.1 (show S.size = 1 by omega)
    simp only [size_leaf, Nat.lt_one_iff] at hj
    exact ⟨hj, rfl⟩
  | succ c ih =>
    cases S with
    | leaf =>
      obtain rfl : j = 0 := by simpa using hj
      simp only [split_leaf_zero, vine_succ, node.injEq, true_and] at h
      have := congrArg size h
      simp at this
    | node a b =>
      simp only [size_node] at hj
      by_cases ha : j < a.size
      · rw [split_node_of_lt ha, vine_succ, node.injEq] at h
        exact absurd h.1 (split_ne_leaf ha)
      · rw [split_node_of_le (by omega), vine_succ, node.injEq] at h
        obtain ⟨rfl, h2⟩ := h
        simp only [size_leaf] at h2 ha hj
        obtain ⟨h3, rfl⟩ := ih h2 (by omega)
        exact ⟨by omega, rfl⟩

/-- The leaf addresses of the right vine with `c + 1` leaves. -/
theorem leaves_vine (c : ℕ) :
    (vine c).leaves = (List.range c).map (fun i => List.replicate i true ++ [false]) ++
      [List.replicate c true] := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [vine_succ, leaves_node, ih, List.range_succ_eq_map]
    simp [List.replicate_succ, Function.comp_def]

/-- The complete binary tree of depth `d`, with `2 ^ d` leaves. -/
def full : ℕ → PrefixTree
  | 0 => leaf
  | d + 1 => node (full d) (full d)

/-- The leaf addresses of `full d` are exactly the words of length `d`. -/
theorem mem_leaves_full {w : List Bool} {d : ℕ} : w ∈ (full d).leaves ↔ w.length = d := by
  induction d generalizing w with
  | zero => cases w <;> simp [full]
  | succ d ih =>
    rcases w with _ | ⟨b, w⟩
    · simp [full]
    · cases b <;> simp [full, ih]

/-! ### Refinement and joins -/

/-- `U.Refines T` means that `U` arises from `T` by grafting a tree at each leaf. -/
def Refines : PrefixTree → PrefixTree → Prop
  | _, leaf => True
  | leaf, node _ _ => False
  | node a b, node c d => a.Refines c ∧ b.Refines d

@[simp] theorem refines_leaf (U : PrefixTree) : U.Refines leaf := by
  cases U <;> trivial

@[simp] theorem not_leaf_refines_node (c d : PrefixTree) : ¬leaf.Refines (node c d) := id

@[simp] theorem node_refines_node {a b c d : PrefixTree} :
    (node a b).Refines (node c d) ↔ a.Refines c ∧ b.Refines d := Iff.rfl

@[refl] theorem Refines.refl (T : PrefixTree) : T.Refines T := by
  induction T with
  | leaf => trivial
  | node a b iha ihb => exact ⟨iha, ihb⟩

theorem Refines.trans {T U V : PrefixTree} (h₁ : V.Refines U) (h₂ : U.Refines T) : V.Refines T := by
  induction T generalizing U V with
  | leaf => exact refines_leaf V
  | node c d ihc ihd =>
    cases U with
    | leaf => exact h₂.elim
    | node a b =>
      cases V with
      | leaf => exact h₁.elim
      | node e f => exact ⟨ihc h₁.1 h₂.1, ihd h₁.2 h₂.2⟩

/-- The least common refinement of two trees: the union of the two trees, viewed as sets of
vertices. -/
def join : PrefixTree → PrefixTree → PrefixTree
  | leaf, T => T
  | node a b, leaf => node a b
  | node a b, node c d => node (join a c) (join b d)

@[simp] theorem join_leaf_left (T : PrefixTree) : join leaf T = T := rfl

@[simp] theorem join_leaf_right (T : PrefixTree) : join T leaf = T := by
  cases T <;> rfl

@[simp] theorem join_node_node (a b c d : PrefixTree) :
    join (node a b) (node c d) = node (join a c) (join b d) := rfl

/-- The join of two trees refines the first one. -/
theorem join_refines_left (T U : PrefixTree) : (join T U).Refines T := by
  induction T generalizing U with
  | leaf => simp
  | node a b iha ihb =>
    cases U with
    | leaf => exact Refines.refl _
    | node c d => exact ⟨iha c, ihb d⟩

/-- The join of two trees refines the second one. -/
theorem join_refines_right (T U : PrefixTree) : (join T U).Refines U := by
  induction T generalizing U with
  | leaf => exact Refines.refl _
  | node a b iha ihb =>
    cases U with
    | leaf => simp
    | node c d => exact ⟨iha c, ihb d⟩

/-- A tree that refines both `T` and `U` refines `join T U`, so `join T U` is the least common
refinement of `T` and `U`. -/
theorem refines_join : ∀ {T U W : PrefixTree}, W.Refines T → W.Refines U → W.Refines (join T U)
  | .leaf, _, _, _, h => by simpa using h
  | .node _ _, .leaf, _, h, _ => by simpa using h
  | .node _ _, .node _ _, .leaf, h, _ => h.elim
  | .node _ _, .node _ _, .node _ _, h, h' => ⟨refines_join h.1 h'.1, refines_join h.2 h'.2⟩

theorem leaves_ne_nil (T : PrefixTree) : T.leaves ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [length_leaves] at this
  have := T.size_pos
  simp_all

/-- The complete tree of depth `d` refines every tree whose leaves have depth at most `d`. -/
theorem refines_full (T : PrefixTree) (d : ℕ) (h : ∀ w ∈ T.leaves, w.length ≤ d) :
    (full d).Refines T := by
  induction T generalizing d with
  | leaf => simp
  | node l r ihl ihr =>
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (leaves_ne_nil l)
    have hd := h (false :: w) (by simp [hw])
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by simp at hd; omega⟩
    refine ⟨ihl d fun v hv => ?_, ihr d fun v hv => ?_⟩
    · simpa using h (false :: v) (by simp [hv])
    · simpa using h (true :: v) (by simp [hv])

/-- Each leaf address of a refinement of `T` extends a leaf address of `T`. -/
theorem Refines.leaves {T U : PrefixTree} (h : U.Refines T) :
    ∀ v ∈ U.leaves, ∃ w ∈ T.leaves, w <+: v := by
  induction T generalizing U with
  | leaf => intro v _; exact ⟨[], by simp, List.nil_prefix⟩
  | node c d ihc ihd =>
    cases U with
    | leaf => exact h.elim
    | node a b =>
      intro v hv
      simp only [leaves_node, List.mem_append, List.mem_map] at hv
      rcases hv with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · obtain ⟨w, hw, hwv⟩ := ihc h.1 v hv
        exact ⟨false :: w, by simp [hw], List.cons_prefix_cons.2 ⟨rfl, hwv⟩⟩
      · obtain ⟨w, hw, hwv⟩ := ihd h.2 v hv
        exact ⟨true :: w, by simp [hw], List.cons_prefix_cons.2 ⟨rfl, hwv⟩⟩

/-! ### Reachability by leaf splits -/

/-- `SplitReach T U` means that `U` arises from `T` by a finite sequence of leaf splits. -/
inductive SplitReach : PrefixTree → PrefixTree → Prop
  /-- Every tree is reached from itself by no splits. -/
  | refl (T : PrefixTree) : SplitReach T T
  /-- Splitting a leaf of a reached tree gives a reached tree. -/
  | step {T U : PrefixTree} (h : SplitReach T U) (i : ℕ) (hi : i < U.size) :
      SplitReach T (U.split i)

theorem SplitReach.trans {T U V : PrefixTree} (h₁ : SplitReach T U) (h₂ : SplitReach U V) :
    SplitReach T V := by
  induction h₂ with
  | refl => exact h₁
  | step _ i hi ih => exact ih.step i hi

private theorem SplitReach.node_left {a a' : PrefixTree} (h : SplitReach a a') (b : PrefixTree) :
    SplitReach (node a b) (node a' b) := by
  induction h with
  | refl => exact .refl _
  | step _ i hi ih =>
    have := ih.step i (by simp; omega)
    rwa [split_node_of_lt hi] at this

private theorem SplitReach.node_right (a : PrefixTree) {b b' : PrefixTree} (h : SplitReach b b') :
    SplitReach (node a b) (node a b') := by
  induction h with
  | refl => exact .refl _
  | step _ i hi ih =>
    have := ih.step (a.size + i) (by simp; omega)
    rwa [split_node_of_le (by omega), Nat.add_sub_cancel_left] at this

private theorem SplitReach.leaf_left (U : PrefixTree) : SplitReach leaf U := by
  induction U with
  | leaf => exact .refl _
  | node a b iha ihb =>
    have h₀ : SplitReach leaf (node leaf leaf) := (SplitReach.refl leaf).step 0 (by simp)
    exact (h₀.trans (iha.node_left leaf)).trans (ihb.node_right a)

/-- Every refinement of a tree is reached from it by leaf splits. -/
theorem SplitReach.of_refines {T U : PrefixTree} (h : U.Refines T) : SplitReach T U := by
  induction T generalizing U with
  | leaf => exact SplitReach.leaf_left U
  | node c d ihc ihd =>
    cases U with
    | leaf => exact h.elim
    | node a b => exact ((ihc h.1).node_left d).trans ((ihd h.2).node_right a)

end PrefixTree

end ThompsonV
