/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.SplayTree.Amortized

/-!
# Splay-tree dictionary amortized analysis

Dictionary operations, their set semantics, and logarithmic amortized bounds for
individual operations and legal runs of a forest of splay trees.

Source: D. D. Sleator and R. E. Tarjan, "Self-Adjusting Binary Search Trees",
Journal of the ACM 32(3) (1985), 652–686, §§2–3.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.Algorithms.Lean.SplayTree.Dictionary

/-- A dictionary operation on one selected splay tree, each at one key: `access key`,
`insert key`, `delete key` or `split key`. -/
inductive Operation (α : Type u) where
  | access (key : α)
  | insert (key : α)
  | delete (key : α)
  | split (key : α)

/-- Delete by splaying the key, then splaying beyond the maximum of its left subtree.
The second component counts rotations plus one constant charge. -/
def eraseWithCost {α : Type u} [LinearOrder α] (x : α) (t : BinaryTree α) :
    BinaryTree α × ℕ :=
  let s := splay x t
  match s with
  | .nil => (.nil, rotations x t + 1)
  | .node k l r =>
      if x = k then
        let joined := match splay x l with
          | .nil => r
          | .node a ll _ => .node a ll r
        (joined, rotations x t + rotations x l + 1)
      else (s, rotations x t + 1)

/-- Execute one operation, returning all output trees and rotations plus one.
Split keeps the pivot in the lower part, partitioning into keys at most and greater than it. -/
def step {α : Type u} [LinearOrder α] (op : Operation α) (t : BinaryTree α) :
    List (BinaryTree α) × ℕ :=
  match op with
  | .access x => ([splay x t], rotations x t + 1)
  | .insert x => ([SplayTree.insert x t], rotations x t + 1)
  | .delete x =>
      let result := eraseWithCost x t
      ([result.1], result.2)
  | .split x =>
      let s := splay x t
      let parts := SplayTree.split x s
      let lower := if root? s = some x then .node x parts.1 .nil else parts.1
      ([lower, parts.2], rotations x t + 1)

/-- Set semantics of an operation on a tree `t`, read from the output trees of `step`.
For `access x`, `contains x t` is true exactly when `x ∈ t`, and the keys of the output
trees are exactly those of `t`. For `insert x`, the keys of the output trees are those of
`t` together with `x`; for `delete x`, those of `t` other than `x`. For `split x`, the
first part holds exactly the keys of `t` that are at most `x`, and the second part exactly
those greater than `x`. -/
def Correct {α : Type u} [LinearOrder α] (op : Operation α) (t : BinaryTree α) : Prop :=
  let outputs := (step op t).1
  match op with
  | .access x =>
      (contains x t = true ↔ x ∈ t) ∧
        ∀ y, (∃ s ∈ outputs, y ∈ s) ↔ y ∈ t
  | .insert x => ∀ y, (∃ s ∈ outputs, y ∈ s) ↔ y = x ∨ y ∈ t
  | .delete x => ∀ y, (∃ s ∈ outputs, y ∈ s) ↔ y ≠ x ∧ y ∈ t
  | .split x =>
      (∀ y, y ∈ outputs[0]?.getD .nil ↔ y ≤ x ∧ y ∈ t) ∧
        (∀ y, y ∈ outputs[1]?.getD .nil ↔ x < y ∧ y ∈ t)

/-- The unit-weight potential of a collection is the sum of its tree potentials. -/
noncomputable def forestPotential {α : Type u} (trees : List (BinaryTree α)) : ℝ :=
  (trees.map potential).sum

/-- Total number of keys stored across the trees, counting each dictionary separately. -/
def forestSize {α : Type u} (trees : List (BinaryTree α)) : ℕ :=
  (trees.map BinaryTree.numNodes).sum

/-- Run from one empty dictionary. A command selects a tree by index; a split replaces
that tree with both parts, so subsequent commands may select either part. -/
def run {α : Type u} [LinearOrder α] (commands : ℕ → ℕ × Operation α) :
    ℕ → List (BinaryTree α)
  | 0 => [.nil]
  | i + 1 =>
      let trees := run commands i
      let command := commands i
      let result := step command.2 (trees[command.1]?.getD .nil)
      trees.take command.1 ++ result.1 ++ trees.drop (command.1 + 1)

/-- Rotation cost plus the constant charge for the indexed operation in a run. -/
def runCost {α : Type u} [LinearOrder α] (commands : ℕ → ℕ × Operation α) (i : ℕ) : ℕ :=
  let command := commands i
  (step command.2 ((run commands i)[command.1]?.getD .nil)).2

open BinarySearchTree

private theorem log_size_le (a n : ℕ) (hn : 1 ≤ n) (ha : a ≤ n) :
    Real.logb 2 (a : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  rcases Nat.eq_zero_or_pos a with h | h
  · simp only [h, Nat.cast_zero, Real.logb_zero]
    exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  · exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast h)
      (by exact_mod_cast ha)

private theorem split_size {α : Type u} [LinearOrder α] (x : α) (t : BinaryTree α) :
    (SplayTree.split x t).1.numNodes + (SplayTree.split x t).2.numNodes ≤ t.numNodes := by
  induction t with
  | nil => simp [SplayTree.split]
  | node k l r ihl ihr =>
      by_cases h : x < k
      · simpa [SplayTree.split, h, BinaryTree.numNodes, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using Nat.add_le_add_right ihl (r.numNodes + 1)
      · by_cases h' : k < x
        · simpa [SplayTree.split, h, h', BinaryTree.numNodes, Nat.add_assoc,
            Nat.add_comm, Nat.add_left_comm] using Nat.add_le_add_left ihr (l.numNodes + 1)
        · simp [SplayTree.split, h, h', BinaryTree.numNodes]

private theorem split_potential {α : Type u} [LinearOrder α] (x : α) (t : BinaryTree α) :
    potential (SplayTree.split x t).1 + potential (SplayTree.split x t).2 ≤ potential t := by
  induction t with
  | nil => simp [SplayTree.split, potential]
  | node k l r ihl ihr =>
      have hn : 1 ≤ (BinaryTree.node k l r).numNodes := by simp
      have hl := split_size x l
      have hr := split_size x r
      by_cases h : x < k
      · have hs : (BinaryTree.node k (SplayTree.split x l).2 r).numNodes ≤
            (BinaryTree.node k l r).numNodes := by simp only [BinaryTree.numNodes] at *; omega
        have hb := log_size_le _ _ hn hs
        simp only [SplayTree.split, ite_eq_left h, potential]
        linarith
      · by_cases h' : k < x
        · have hs : (BinaryTree.node k l (SplayTree.split x r).1).numNodes ≤
              (BinaryTree.node k l r).numNodes := by simp only [BinaryTree.numNodes] at *; omega
          have hb := log_size_le _ _ hn hs
          simp only [SplayTree.split, ite_eq_right h, ite_eq_left h', potential]
          linarith
        · have hb : 0 ≤ Real.logb 2 ((BinaryTree.node k l r).numNodes : ℝ) :=
            Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
          simp only [SplayTree.split, ite_eq_right h, ite_eq_right h', potential]
          linarith

private theorem splay_charge {α : Type u} [LinearOrder α] (x : α) (t : BinaryTree α)
    (n : ℕ) (hn : 1 ≤ n) (hs : t.numNodes ≤ n) :
    (rotations x t : ℝ) + 1 + potential (splay x t) - potential t ≤
      3 * Real.logb 2 (n : ℝ) + 2 := by
  have hc := amortized_cost_le x t
  have hr : (rotations x t : ℝ) ≤ cost x t := by
    exact_mod_cast (Nat.le_max_right 1 (rotations x t))
  have hl := log_size_le _ _ hn hs
  linarith

private theorem insert_potential {α : Type u} [LinearOrder α] (x : α)
    (t : BinaryTree α) (n : ℕ) (hn : 1 ≤ n) (hs : t.numNodes ≤ n) :
    potential (SplayTree.insert x t) ≤ potential (splay x t) +
      Real.logb 2 (n : ℝ) + 1 := by
  have hp := split_potential x (splay x t)
  have hsize := split_size x (splay x t)
  rw [numNodes_splay] at hsize
  have hnode : (BinaryTree.node x (SplayTree.split x (splay x t)).1
      (SplayTree.split x (splay x t)).2).numNodes ≤ 2 * n := by
    simp only [BinaryTree.numNodes]; omega
  have hb := log_size_le _ _ (by omega : 1 ≤ 2 * n) hnode
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hlog : Real.logb 2 ((2 * n : ℕ) : ℝ) = 1 + Real.logb 2 (n : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.logb_mul (by norm_num) hn0]
    norm_num
  rw [hlog] at hb
  simp only [SplayTree.insert, potential]
  linarith

private theorem split_spec {α : Type u} [LinearOrder α] (x y : α) (t : BinaryTree α)
    (ho : Ordered t) :
    (y ∈ (SplayTree.split x t).1 ↔ y < x ∧ y ∈ t) ∧
      (y ∈ (SplayTree.split x t).2 ↔ x < y ∧ y ∈ t) := by
  have hb := all_split (x := x) ho
  have hl := all_iff_forall_mem.mp hb.1
  have hr := all_iff_forall_mem.mp hb.2
  constructor
  · constructor
    · intro h; exact ⟨hl y h, mem_of_mem_split (Or.inl h)⟩
    · rintro ⟨hy, ht⟩
      rcases mem_split_of_mem ht hy.ne with h | h
      · exact h
      · exact (lt_asymm hy (hr y h)).elim
  · constructor
    · intro h; exact ⟨hr y h, mem_of_mem_split (Or.inr h)⟩
    · rintro ⟨hy, ht⟩
      rcases mem_split_of_mem ht hy.ne' with h | h
      · exact (lt_asymm hy (hl y h)).elim
      · exact h

private theorem split_correct_ordered {α : Type u} [LinearOrder α] (x : α)
    (t : BinaryTree α) (ho : Ordered t) :
    Correct (.split x) t ∧ ∀ s ∈ (step (.split x) t).1, Ordered s := by
  have hos : Ordered (splay x t) := ordered_splay ho
  have hparts := ordered_split (x := x) hos
  have hbounds := all_split (x := x) hos
  have hroot : root? (splay x t) = some x ↔ x ∈ t := by
    constructor
    · intro h
      cases hs : splay x t with
      | nil => simp [hs] at h
      | node k l r =>
          have hk : k = x := by simpa [hs] using h
          exact mem_splay.mp (hs ▸ (by simp [hk] : x ∈ BinaryTree.node k l r))
    · exact root?_splay_of_mem ho
  constructor
  · change (∀ y, y ∈ (step (.split x) t).1[0]?.getD .nil ↔ y ≤ x ∧ y ∈ t) ∧
      (∀ y, y ∈ (step (.split x) t).1[1]?.getD .nil ↔ x < y ∧ y ∈ t)
    constructor
    · intro y
      have hspec := (split_spec x y (splay x t) hos).1
      simp only [mem_splay] at hspec
      by_cases h : root? (splay x t) = some x
      · have hx := hroot.mp h
        simp only [step, ite_eq_left h, List.getElem?_cons_zero, Option.getD_some, mem_node,
          mem_nil, or_false]
        rw [hspec]
        constructor
        · rintro (⟨hy, ht⟩ | rfl)
          · exact ⟨hy.le, ht⟩
          · exact ⟨le_rfl, hx⟩
        · rintro ⟨hy, ht⟩
          rcases lt_or_eq_of_le hy with hy | hy
          · exact Or.inl ⟨hy, ht⟩
          · exact Or.inr hy
      · have hx : x ∉ t := fun hx => h (hroot.mpr hx)
        simp only [step, ite_eq_right h, List.getElem?_cons_zero, Option.getD_some]
        rw [hspec]
        constructor
        · rintro ⟨hy, ht⟩; exact ⟨hy.le, ht⟩
        · rintro ⟨hy, ht⟩
          exact ⟨lt_of_le_of_ne hy (fun he => hx (he ▸ ht)), ht⟩
    · intro y
      simpa only [step, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
        mem_splay] using (split_spec x y (splay x t) hos).2
  · intro s hs
    by_cases h : root? (splay x t) = some x
    · simp only [step, ite_eq_left h, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact ⟨hparts.1, trivial, hbounds.1, trivial⟩
      · exact hparts.2
    · simp only [step, ite_eq_right h, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact hparts.1
      · exact hparts.2

private theorem split_charge {α : Type u} [LinearOrder α] (x : α) (t : BinaryTree α)
    (n : ℕ) (hn : 1 ≤ n) (hs : t.numNodes ≤ n) :
    ((step (.split x) t).2 : ℝ) + forestPotential (step (.split x) t).1 - potential t ≤
      4 * Real.logb 2 (n : ℝ) + 3 := by
  have hc := splay_charge x t n hn hs
  have hp := split_potential x (splay x t)
  have hz := split_size x (splay x t)
  rw [numNodes_splay] at hz
  by_cases h : root? (splay x t) = some x
  · have hn2 : (BinaryTree.node x (SplayTree.split x (splay x t)).1 .nil).numNodes ≤
        2 * n := by simp only [BinaryTree.numNodes]; omega
    have hb2 := log_size_le _ _ (by omega : 1 ≤ 2 * n) hn2
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.logb_mul (by norm_num) hn0] at hb2
    norm_num at hb2
    simp only [step, ite_eq_left h, forestPotential, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, potential, BinaryTree.numNodes, Nat.cast_add,
      Nat.cast_one, add_zero]
    linarith
  · have hl : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
    simp only [step, ite_eq_right h, forestPotential, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.cast_add, Nat.cast_one]
    linarith

private theorem splay_past_max {α : Type u} [LinearOrder α] (x : α) (n : ℕ) :
    ∀ (t : BinaryTree α), t.numNodes ≤ n → All (· < x) t →
      ∀ a l r, splay x t = .node a l r → r = .nil := by
  induction n with
  | zero =>
      intro t ht _ a l r hs
      cases t with
      | nil => simp at hs
      | node k tl tr => simp at ht
  | succ n ih =>
      intro t ht ha a l r hs
      cases t with
      | nil => simp at hs
      | node k tl tr =>
          have hk : k < x := ha.2.1
          cases tr with
          | nil =>
              unfold splay at hs
              simp only [ite_eq_right hk.ne', ite_eq_right (not_lt_of_gt hk),
                BinaryTree.node.injEq] at hs
              exact hs.2.2.symm
          | node b bl br =>
              have hb : b < x := ha.2.2.2.1
              have hbr : br.numNodes ≤ n := by simp only [BinaryTree.numNodes] at ht; omega
              have hAll : All (· < x) br := ha.2.2.2.2
              cases hsbr : splay x br with
              | nil =>
                  have hz : br.numNodes = 0 := by
                    have hz := numNodes_splay (x := x) (t := br)
                    simpa only [hsbr, BinaryTree.numNodes] using hz.symm
                  have he : br = .nil := by cases br <;> simp_all
                  unfold splay at hs
                  simp only [ite_eq_right hk.ne', ite_eq_right (not_lt_of_gt hk),
                    ite_eq_right hb.ne', ite_eq_left hb, he, splay_nil] at hs
                  simp only [BinaryTree.node.injEq] at hs
                  exact hs.2.2.symm
              | node d dl dr =>
                  have he := ih br hbr hAll d dl dr hsbr
                  unfold splay at hs
                  simp only [ite_eq_right hk.ne', ite_eq_right (not_lt_of_gt hk),
                    ite_eq_right hb.ne', ite_eq_left hb, hsbr, he,
                    BinaryTree.node.injEq] at hs
                  exact hs.2.2.symm

private theorem erase_spec {α : Type u} [LinearOrder α] (x : α) (t : BinaryTree α)
    (ho : Ordered t) :
    (∀ y, y ∈ (eraseWithCost x t).1 ↔ y ≠ x ∧ y ∈ t) ∧
      Ordered (eraseWithCost x t).1 := by
  have hos := ordered_splay (x := x) ho
  have hmem : ∀ y, y ∈ splay x t ↔ y ∈ t := fun _ => mem_splay
  cases hs : splay x t with
  | nil =>
      simp only [eraseWithCost, hs]
      constructor
      · intro y
        have he : y ∉ t := by simpa only [hs, mem_nil, false_iff] using hmem y
        simp [he]
      · trivial
  | node k l r =>
      rw [hs] at hos hmem
      by_cases hx : x = k
      · subst k
        have hl := hos.1
        have hr := hos.2.1
        have hal := hos.2.2.1
        have har := hos.2.2.2
        have hjoin := ordered_splay (x := x) hl
        have hleft : ∀ y, y ∈ splay x l ↔ y ∈ l := fun _ => mem_splay
        cases hj : splay x l with
        | nil =>
            simp only [eraseWithCost, hs, hj]
            constructor
            · intro y
              have hyx : y ∈ r → y ≠ x := fun hy =>
                ((all_iff_forall_mem.mp har) y hy).ne'
              have hempty : y ∈ l ↔ False := by simpa [hj] using (hleft y).symm
              rw [← hmem y, mem_node, hempty]
              simp only [false_or]
              constructor
              · intro hy; exact ⟨hyx hy, Or.inr hy⟩
              · rintro ⟨hyx', he | he⟩
                · exact (hyx' he).elim
                · exact he
            · exact hr
        | node a ll rr =>
            have hrr := splay_past_max x l.numNodes l le_rfl hal a ll rr hj
            subst rr
            rw [hj] at hjoin hleft
            simp only [eraseWithCost, hs, hj]
            have ha : a < x := (all_iff_forall_mem.mp hal) a
              ((hleft a).mp (by simp))
            constructor
            · intro y
              have hln : y ∈ l → y ≠ x := fun hy =>
                ((all_iff_forall_mem.mp hal) y hy).ne
              have hrn : y ∈ r → y ≠ x := fun hy =>
                ((all_iff_forall_mem.mp har) y hy).ne'
              rw [← hmem y, mem_node, ← hleft y]
              simp only [mem_node, mem_nil, or_false]
              constructor
              · intro hy
                rcases hy with hy | hy | hy
                · exact ⟨hln ((hleft y).mp (Or.inl hy)), Or.inl (Or.inl hy)⟩
                · exact ⟨hy ▸ ha.ne, Or.inl (Or.inr hy)⟩
                · exact ⟨hrn hy, Or.inr (Or.inr hy)⟩
              · rintro ⟨hyx, (hy | hy) | hy | hy⟩
                · exact Or.inl hy
                · exact Or.inr (Or.inl hy)
                · exact (hyx hy).elim
                · exact Or.inr (Or.inr hy)
            · refine ⟨hjoin.1, hr, hjoin.2.2.1, ?_⟩
              rw [all_iff_forall_mem]
              exact fun y hy => lt_trans ha ((all_iff_forall_mem.mp har) y hy)
      · have hnx : x ∉ t := by
          intro hxt
          have hxroot := root?_splay_of_mem ho hxt
          simp [hs] at hxroot
          exact hx hxroot.symm
        simp only [eraseWithCost, hs, ite_eq_right hx]
        constructor
        · intro y
          rw [hmem y]
          constructor
          · intro hy; exact ⟨fun he => hnx (he ▸ hy), hy⟩
          · exact And.right
        · exact hos

private theorem erase_charge {α : Type u} [LinearOrder α] (x : α) (t : BinaryTree α)
    (n : ℕ) (hn : 1 ≤ n) (hs : t.numNodes ≤ n) :
    ((eraseWithCost x t).2 : ℝ) + potential (eraseWithCost x t).1 - potential t ≤
      7 * Real.logb 2 (n : ℝ) + 4 := by
  have hc := splay_charge x t n hn hs
  have hlgn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hz : (splay x t).numNodes ≤ n := by rwa [numNodes_splay]
  cases ht : splay x t with
  | nil =>
      simp only [eraseWithCost, ht, Nat.cast_add, Nat.cast_one, potential] at hc ⊢
      linarith
  | node k l r =>
      rw [ht] at hz hc
      have hls : l.numNodes ≤ n := by simp only [BinaryTree.numNodes] at hz; omega
      have hcls := splay_charge x l n hn hls
      by_cases hx : x = k
      · have hroot : 0 ≤ Real.logb 2 ((BinaryTree.node k l r).numNodes : ℝ) :=
          Real.logb_nonneg (by norm_num) (by exact_mod_cast (by simp :
            1 ≤ (BinaryTree.node k l r).numNodes))
        cases hj : splay x l with
        | nil =>
            simp only [eraseWithCost, ht, ite_eq_left hx, hj, Nat.cast_add, Nat.cast_one]
            simp only [potential] at hc
            rw [hj] at hcls
            simp only [potential] at hcls
            linarith
        | node a ll rr =>
            have hzs := numNodes_splay (x := x) (t := l)
            rw [hj] at hzs hcls
            have hjz : (BinaryTree.node a ll r).numNodes ≤ n := by
              simp only [BinaryTree.numNodes] at hz hzs ⊢; omega
            have hb := log_size_le _ _ hn hjz
            have hrr := potential_nonneg rr
            have hrootl : 0 ≤ Real.logb 2 ((BinaryTree.node a ll rr).numNodes : ℝ) :=
              Real.logb_nonneg (by norm_num) (by exact_mod_cast (by simp :
                1 ≤ (BinaryTree.node a ll rr).numNodes))
            simp only [eraseWithCost, ht, ite_eq_left hx, hj, Nat.cast_add, Nat.cast_one,
              potential]
            simp only [potential] at hc hcls
            linarith
      · simp only [eraseWithCost, ht, ite_eq_right hx, Nat.cast_add, Nat.cast_one]
        linarith

private theorem step_bound {α : Type u} [LinearOrder α] (op : Operation α)
    (t : BinaryTree α) (n : ℕ) (ho : Ordered t) (hn : 1 ≤ n) (hs : t.numNodes ≤ n) :
    ((step op t).2 : ℝ) + forestPotential (step op t).1 - potential t ≤
        8 * (Real.logb 2 (n : ℝ) + 1) ∧
      Correct op t ∧ ∀ s ∈ (step op t).1, Ordered s := by
  have hlgn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  cases op with
  | access x =>
      have hc := splay_charge x t n hn hs
      refine ⟨?_, ?_, ?_⟩
      · simpa [step, forestPotential, Nat.cast_add, Nat.cast_one] using
          (by linarith : (rotations x t : ℝ) + 1 + potential (splay x t) - potential t ≤
            8 * (Real.logb 2 (n : ℝ) + 1))
      · exact ⟨contains_eq_true_iff ho, fun y => by simp [step, mem_splay]⟩
      · intro s hs'
        have he : s = splay x t := by simpa [step] using hs'
        exact he ▸ ordered_splay ho
  | insert x =>
      have hc := splay_charge x t n hn hs
      have hp := insert_potential x t n hn hs
      refine ⟨?_, ?_, ?_⟩
      · simp only [step, forestPotential, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, Nat.cast_add, Nat.cast_one]
        linarith
      · intro y; simp [step, mem_insert]
      · intro s hs'
        have he : s = SplayTree.insert x t := by simpa [step] using hs'
        exact he ▸ ordered_insert ho
  | delete x =>
      have hc := erase_charge x t n hn hs
      have hspec := erase_spec x t ho
      refine ⟨?_, ?_, ?_⟩
      · simp only [step, forestPotential, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero]
        linarith
      · intro y; simpa [step] using hspec.1 y
      · intro s hs'
        have he : s = (eraseWithCost x t).1 := by simpa [step] using hs'
        exact he ▸ hspec.2
  | split x =>
      have hc := split_charge x t n hn hs
      exact ⟨by linarith, split_correct_ordered x t ho⟩

private theorem forest_nonneg {α : Type u} (ts : List (BinaryTree α)) :
    0 ≤ forestPotential ts := by
  induction ts with
  | nil => simp [forestPotential]
  | cons t ts ih =>
      have ht := potential_nonneg t
      simpa [forestPotential] using add_nonneg ht ih

private theorem selected_mem_size {α : Type u} (ts : List (BinaryTree α)) (j : ℕ)
    (hj : j < ts.length) :
    ts[j]?.getD .nil ∈ ts ∧ (ts[j]?.getD .nil).numNodes ≤ forestSize ts := by
  induction ts generalizing j with
  | nil => simp at hj
  | cons t ts ih =>
      cases j with
      | zero => simp [forestSize]
      | succ j =>
          have hjs : j < ts.length := by simpa using hj
          have hh := ih j hjs
          simp only [List.getElem?_cons_succ]
          refine ⟨List.mem_cons_of_mem _ hh.1, ?_⟩
          simp only [forestSize, List.map_cons, List.sum_cons] at hh ⊢
          omega

private theorem replace_potential {α : Type u} (ts out : List (BinaryTree α)) (j : ℕ)
    (hj : j < ts.length) :
    forestPotential (ts.take j ++ out ++ ts.drop (j + 1)) =
      forestPotential ts + forestPotential out - potential (ts[j]?.getD .nil) := by
  induction ts generalizing j with
  | nil => simp at hj
  | cons t ts ih =>
      cases j with
      | zero => simp [forestPotential]; ring
      | succ j =>
          have hh := ih j (by simpa using hj)
          simp only [List.take_succ_cons, List.drop_succ_cons, List.getElem?_cons_succ,
            List.cons_append, forestPotential, List.map_cons, List.sum_cons] at hh ⊢
          rw [hh]
          ring

private theorem replace_ordered {α : Type u} [LinearOrder α]
    (ts out : List (BinaryTree α)) (j : ℕ)
    (ht : ∀ t ∈ ts, Ordered t) (ho : ∀ t ∈ out, Ordered t) :
    ∀ t ∈ ts.take j ++ out ++ ts.drop (j + 1), Ordered t := by
  intro t hm
  simp only [List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · exact ht t (List.mem_of_mem_take hm)
  · exact ho t hm
  · exact ht t (List.mem_of_mem_drop hm)

private theorem run_ordered {α : Type u} [LinearOrder α]
    (commands : ℕ → ℕ × Operation α) (m n : ℕ) (hn : 1 ≤ n)
    (hlegal : ∀ i < m, (commands i).1 < (run commands i).length)
    (hsize : ∀ i ≤ m, forestSize (run commands i) ≤ n) :
    ∀ i ≤ m, ∀ t ∈ run commands i, Ordered t := by
  intro i hi
  induction i with
  | zero => simp [run, Ordered]
  | succ i ih =>
      have him : i < m := by omega
      have hord := ih (by omega)
      have hsel := selected_mem_size (run commands i) (commands i).1 (hlegal i him)
      have hs : ((run commands i)[(commands i).1]?.getD .nil).numNodes ≤ n :=
        hsel.2.trans (hsize i (by omega))
      have hb := step_bound (commands i).2 _ n (hord _ hsel.1) hn hs
      exact replace_ordered (run commands i)
        (step (commands i).2 ((run commands i)[(commands i).1]?.getD .nil)).1
        (commands i).1 hord hb.2.2

private theorem run_bound {α : Type u} [LinearOrder α]
    (commands : ℕ → ℕ × Operation α) (m n : ℕ) (hn : 1 ≤ n)
    (hlegal : ∀ i < m, (commands i).1 < (run commands i).length)
    (hsize : ∀ i ≤ m, forestSize (run commands i) ≤ n) :
    (∑ i ∈ Finset.range m, (runCost commands i : ℝ)) ≤
      8 * ((m : ℝ) * Real.logb 2 (n : ℝ) + m) := by
  have hord := run_ordered commands m n hn hlegal hsize
  have hb := PotentialMethod.sum_cost_le_of_amortizedCost_le forestPotential (run commands)
    (fun i => (runCost commands i : ℝ))
    (fun _ => 8 * (Real.logb 2 (n : ℝ) + 1)) m (by
      intro i hi
      have hsel := selected_mem_size (run commands i) (commands i).1 (hlegal i hi)
      have hs := hsel.2.trans (hsize i hi.le)
      have hstep := (step_bound (commands i).2 _ n (hord i hi.le _ hsel.1) hn hs).1
      have he := replace_potential (run commands i)
        (step (commands i).2 ((run commands i)[(commands i).1]?.getD .nil)).1
        (commands i).1 (hlegal i hi)
      simp only [PotentialMethod.amortizedCost, runCost, run]
      rw [he]
      linarith)
  have hzero : forestPotential (run commands 0) = 0 := by simp [run, forestPotential, potential]
  have hfinal := forest_nonneg (run commands m)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hzero] at hb
  nlinarith

/-- **Logarithmic amortized bounds for splay-tree dictionary operations.** A uniform
positive constant bounds each insertion, deletion, split, and access by
`C (log₂ n + 1)` rotations plus change in the unit-weight potential. Inputs are finite
binary search trees over a linearly ordered key type; `n ≥ 1` bounds their size.
Every operation has its dictionary set semantics and preserves strict search-tree order.
Insertion uses the existing splay-and-split implementation; deletion joins by splaying
past the maximum of the left subtree. Split uses the existing strict partition after
splaying and retains a present pivot in the lower part (`≤ x`, `> x`). Both output
potentials are charged. Empty trees, duplicate insertions, and absent keys are allowed.

Any legal sequence of `m` operations starting from an empty dictionary costs at most
`C (m log₂ n + m)` and keeps all trees ordered, where `n ≥ 1` bounds the largest total
number of stored keys. Both split outputs remain available; selecting a tree is a
unit-cost handle operation, and traversing the list of handles is not charged.
The cost model counts the rotations performed by the prerequisite `splay` plus one
per dictionary operation. The unit-weight instance of `access_lemma_weighted` and
the potential method underlying `balance_theorem` supply the amortized analysis.

Source: D. D. Sleator and R. E. Tarjan, "Self-Adjusting Binary Search Trees",
Journal of the ACM 32(3) (1985), 652–686, §§2–3. -/
public theorem logarithmic_amortized_cost :
    ∃ C : ℝ, 0 < C ∧
      (∀ {α : Type u} [LinearOrder α] (op : Operation α) (t : BinaryTree α) (n : ℕ)
        (hordered : BinarySearchTree.Ordered t) (hn : 1 ≤ n) (hsize : t.numNodes ≤ n),
        ((step op t).2 : ℝ) + forestPotential (step op t).1 - potential t ≤
            C * (Real.logb 2 (n : ℝ) + 1) ∧
          Correct op t ∧
          ∀ s ∈ (step op t).1, BinarySearchTree.Ordered s) ∧
      (∀ {α : Type u} [LinearOrder α] (commands : ℕ → ℕ × Operation α) (m n : ℕ)
        (hn : 1 ≤ n)
        (hlegal : ∀ i < m, (commands i).1 < (run commands i).length)
        (hsize : ∀ i ≤ m, forestSize (run commands i) ≤ n),
        (∑ i ∈ Finset.range m, (runCost commands i : ℝ)) ≤
            C * ((m : ℝ) * Real.logb 2 (n : ℝ) + m) ∧
          ∀ i ≤ m, ∀ t ∈ run commands i, BinarySearchTree.Ordered t)
    := ⟨8, by norm_num, fun op t n hordered hn hsize => step_bound op t n hordered hn hsize,
      fun commands m n hn hlegal hsize =>
        ⟨run_bound commands m n hn hlegal hsize,
          run_ordered commands m n hn hlegal hsize⟩⟩

end Cslib.Algorithms.Lean.SplayTree.Dictionary
