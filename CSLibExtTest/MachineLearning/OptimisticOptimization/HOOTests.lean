/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.OptimisticOptimization.HOO

/-!
# HOO tests

The first three rounds of HOO by hand, with indices counted from `0` as in Lean (the source's node
`(h, i)` is the node `(h, i - 1)` here). In round 1 only the root is in `𝒯_0`, both its children
have B-value `+∞`, and the tie-breaking rule of round 1 chooses the node played. With the rules that
always choose the child `0`, round 2 plays `(1, 1)` whatever the first reward, as the B-value of
`(1, 0)` is then finite; the B-values at the end of round 2 are `y_t + (2 log 2) ^ (1/2) + ν₁ ρ`;
and round 3 plays `(2, 0)` after the rewards `(1, 0)` and `(2, 2)` after the rewards `(0, 1)`. After
the rewards `(1, 0, 1/2)`, the node `(2, 0)` of round 3 counts for its strict ancestors `(1, 0)` and
the root, in their numbers of plays, average rewards and U-values, while a node with no play below
it has U-value `+∞`. On the tree with the root and its two children, whose values are `2` and `3`,
the root's B-value is its value `1` when that value is `1`, and the larger B-value `3` of its
children when its value is `4`, the two branches of the `min`. Facts of every run: the nodes played
are distinct and never the root, and the B-values do not decrease from the root to the next node of
the path. HOO with points chosen in advance is a deterministic strategy, whose kernel in round 3
after the rewards `(1, 0)` is the point mass at the point of `(2, 0)`.
-/

namespace CSLibExtTest.MachineLearning.OptimisticOptimization.HOO

open Cslib.MachineLearning.OptimisticOptimization Cslib.MachineLearning.OptimisticOptimization.HOO

/-- Round 1: only the root is in `𝒯_0`, both children have B-value `+∞`, and the tie-breaking rule
chooses the node played. -/
theorem hooNode_zero (ν₁ ρ : ℝ) (τ : ℕ → Node 2 → Fin 2) (y : Fin 0 → ℝ) :
    hooNode ν₁ ρ τ 0 y = Node.root.child (τ 0 Node.root) := by
  have htree : tree (nodes ν₁ ρ τ y) = {Node.root} := by simp [tree]
  have hc : ∀ k, Node.root.child k ∉ tree (nodes ν₁ ρ τ y) := fun k ↦ by
    rw [htree, Finset.mem_singleton]; exact Node.child_ne_root _ _
  have hn : nextChild (τ 0) (hooBValue ν₁ ρ τ y) Node.root = Node.root.child (τ 0 Node.root) := by
    unfold nextChild hooBValue
    rw [bValue_of_not_mem _ (hc 0), bValue_of_not_mem _ (hc 1)]
    simp
  rw [hooNode_eq, descend_of_mem _ _ (root_mem_tree _), hn, descend_of_not_mem _ _ (hc _)]

/-- The rules that always choose the child `0`, the source's `(h + 1, 2i - 1)`. -/
def τ₀ : ℕ → Node 2 → Fin 2 := fun _ _ ↦ 0

/-- With the rules that choose the child `1`, round 1 plays `(1, 1)`. -/
example (ν₁ ρ : ℝ) (y : Fin 0 → ℝ) : hooNode ν₁ ρ (fun _ _ ↦ 1) 0 y = Node.root.child 1 :=
  hooNode_zero ν₁ ρ _ y

/-- Round 2, with the rules `τ₀`: `𝒯_1 = {(0, 0), (1, 0)}`; the B-value of `(1, 0)` is its U-value,
which is finite, and the B-value of `(1, 1)`, outside `𝒯_1`, is `+∞`, so HOO plays `(1, 1)`,
whatever the first reward. -/
theorem hooNode_one (ν₁ ρ : ℝ) (y : Fin 1 → ℝ) : hooNode ν₁ ρ τ₀ 1 y = Node.root.child 1 := by
  have hns : nodes ν₁ ρ τ₀ y = fun _ ↦ Node.root.child 0 := by
    funext s
    obtain rfl : s = 0 := Subsingleton.elim _ _
    exact hooNode_zero ν₁ ρ τ₀ _
  have htree : tree (nodes ν₁ ρ τ₀ y) = {Node.root, Node.root.child 0} := by
    rw [hns]
    ext a
    simp [tree]
  have h1 : Node.root.child 1 ∉ tree (nodes ν₁ ρ τ₀ y) := by rw [htree]; decide
  have h0 : Node.root.child 0 ∈ tree (nodes ν₁ ρ τ₀ y) := by rw [htree]; decide
  have h00 : (Node.root.child 0).child 0 ∉ tree (nodes ν₁ ρ τ₀ y) := by rw [htree]; decide
  have h01 : (Node.root.child 0).child 1 ∉ tree (nodes ν₁ ρ τ₀ y) := by rw [htree]; decide
  have hcount : count (nodes ν₁ ρ τ₀ y) (Node.root.child 0) ≠ 0 := by rw [hns]; decide
  have hB0 : hooBValue ν₁ ρ τ₀ y (Node.root.child 0) ≠ ⊤ := by
    unfold hooBValue
    rw [bValue_of_mem _ h0, bValue_of_not_mem _ h00, bValue_of_not_mem _ h01, max_self,
      min_top_right, uValue, ite_eq_right hcount]
    exact EReal.coe_ne_top _
  have hB1 : hooBValue ν₁ ρ τ₀ y (Node.root.child 1) = ⊤ := bValue_of_not_mem _ h1
  have hn : nextChild (τ₀ 1) (hooBValue ν₁ ρ τ₀ y) Node.root = Node.root.child 1 := by
    unfold nextChild
    rw [ite_eq_right (by rw [hB1]; exact not_lt.2 le_top),
      ite_eq_left (by rw [hB1]; exact lt_top_iff_ne_top.2 hB0)]
  rw [hooNode_eq, descend_of_mem _ _ (root_mem_tree _), hn, descend_of_not_mem _ _ h1]

/-- The nodes played in the first two rounds with the rules `τ₀` are `(1, 0)` and `(1, 1)`. -/
theorem nodes_two (ν₁ ρ : ℝ) (y : Fin 2 → ℝ) :
    nodes ν₁ ρ τ₀ y = ![Node.root.child 0, Node.root.child 1] := by
  funext s
  fin_cases s
  · exact hooNode_zero ν₁ ρ τ₀ _
  · exact hooNode_one ν₁ ρ _

theorem tree_two (ν₁ ρ : ℝ) (y : Fin 2 → ℝ) :
    tree (nodes ν₁ ρ τ₀ y) = {Node.root, Node.root.child 0, Node.root.child 1} := by
  rw [nodes_two]
  ext a
  simp [tree, Fin.exists_fin_two, eq_comm]

/-- At the end of round 2, the B-values of `(1, 0)` and `(1, 1)` are their U-values
`y_1 + (2 log 2) ^ (1/2) + ν₁ ρ` and `y_2 + (2 log 2) ^ (1/2) + ν₁ ρ`, each node having been
played once. -/
theorem hooBValue_two (ν₁ ρ : ℝ) (y : Fin 2 → ℝ) :
    hooBValue ν₁ ρ τ₀ y (Node.root.child 0) =
        ((y 0 + (2 * Real.log 2) ^ (1 / 2 : ℝ) + ν₁ * ρ : ℝ) : EReal) ∧
      hooBValue ν₁ ρ τ₀ y (Node.root.child 1) =
        ((y 1 + (2 * Real.log 2) ^ (1 / 2 : ℝ) + ν₁ * ρ : ℝ) : EReal) := by
  unfold hooBValue
  rw [tree_two, nodes_two]
  have hf0 : (Finset.univ.filter fun t ↦
      IsDesc (Node.root.child 0) (![Node.root.child 0, Node.root.child 1] t)) = {0} := by decide
  have hf1 : (Finset.univ.filter fun t ↦
      IsDesc (Node.root.child 1) (![Node.root.child 0, Node.root.child 1] t)) = {1} := by decide
  have hc0 : count ![Node.root.child 0, Node.root.child 1] (Node.root.child 0) = 1 := by decide
  have hc1 : count ![Node.root.child 0, Node.root.child 1] (Node.root.child 1) = 1 := by decide
  constructor
  · rw [bValue_of_mem _ (by decide), bValue_of_not_mem _ (by decide),
      bValue_of_not_mem _ (by decide), max_self, min_top_right, uValue, mean, hf0, hc0,
      ite_eq_right one_ne_zero, EReal.coe_eq_coe_iff]
    norm_num [Node.child, Node.root]
  · rw [bValue_of_mem _ (by decide), bValue_of_not_mem _ (by decide),
      bValue_of_not_mem _ (by decide), max_self, min_top_right, uValue, mean, hf1, hc1,
      ite_eq_right one_ne_zero, EReal.coe_eq_coe_iff]
    norm_num [Node.child, Node.root]

/-- Round 3 with the rules `τ₀`, when the second reward is at most the first: the B-value of
`(1, 0)` is at least that of `(1, 1)`, so HOO moves to `(1, 0)`, which is in `𝒯_2`; both its
children have B-value `+∞`, and the rule chooses `(2, 0)`, the node played. -/
theorem hooNode_two (ν₁ ρ : ℝ) (y : Fin 2 → ℝ) (hy : y 1 ≤ y 0) :
    hooNode ν₁ ρ τ₀ 2 y = (Node.root.child 0).child 0 := by
  have htree := tree_two ν₁ ρ y
  obtain ⟨hB0, hB1⟩ := hooBValue_two ν₁ ρ y
  have h0 : Node.root.child 0 ∈ tree (nodes ν₁ ρ τ₀ y) := by rw [htree]; decide
  have h00 : (Node.root.child 0).child 0 ∉ tree (nodes ν₁ ρ τ₀ y) := by rw [htree]; decide
  have h01 : (Node.root.child 0).child 1 ∉ tree (nodes ν₁ ρ τ₀ y) := by rw [htree]; decide
  have hn : nextChild (τ₀ 2) (hooBValue ν₁ ρ τ₀ y) Node.root = Node.root.child 0 := by
    unfold nextChild
    rw [hB0, hB1]
    split_ifs with h1 h2
    · rfl
    · exact absurd (EReal.coe_lt_coe_iff.1 h2) (by linarith)
    · rfl
  have hn' : nextChild (τ₀ 2) (hooBValue ν₁ ρ τ₀ y) (Node.root.child 0) =
      (Node.root.child 0).child 0 := by
    unfold nextChild
    have e0 : hooBValue ν₁ ρ τ₀ y ((Node.root.child 0).child 0) = ⊤ := bValue_of_not_mem _ h00
    have e1 : hooBValue ν₁ ρ τ₀ y ((Node.root.child 0).child 1) = ⊤ := bValue_of_not_mem _ h01
    rw [e0, e1]
    simp [τ₀]
  rw [hooNode_eq, descend_of_mem _ _ (root_mem_tree _), hn, descend_of_mem _ _ h0, hn',
    descend_of_not_mem _ _ h00]

/-- Round 3 with the rules `τ₀`, when the second reward is larger than the first: HOO moves to
`(1, 1)`, whose B-value is larger, and plays its child `(2, 2)`. -/
theorem hooNode_two_of_lt (ν₁ ρ : ℝ) (y : Fin 2 → ℝ) (hy : y 0 < y 1) :
    hooNode ν₁ ρ τ₀ 2 y = (Node.root.child 1).child 0 := by
  have htree := tree_two ν₁ ρ y
  obtain ⟨hB0, hB1⟩ := hooBValue_two ν₁ ρ y
  have h1 : Node.root.child 1 ∈ tree (nodes ν₁ ρ τ₀ y) := by rw [htree]; decide
  have h10 : (Node.root.child 1).child 0 ∉ tree (nodes ν₁ ρ τ₀ y) := by rw [htree]; decide
  have h11 : (Node.root.child 1).child 1 ∉ tree (nodes ν₁ ρ τ₀ y) := by rw [htree]; decide
  have hn : nextChild (τ₀ 2) (hooBValue ν₁ ρ τ₀ y) Node.root = Node.root.child 1 := by
    unfold nextChild
    rw [hB0, hB1]
    split_ifs with h1 h2
    · exact absurd (EReal.coe_lt_coe_iff.1 h1) (by linarith)
    · rfl
    · exact absurd (EReal.coe_lt_coe_iff.2 (by linarith)) h2
  have hn' : nextChild (τ₀ 2) (hooBValue ν₁ ρ τ₀ y) (Node.root.child 1) =
      (Node.root.child 1).child 0 := by
    unfold nextChild
    have e0 : hooBValue ν₁ ρ τ₀ y ((Node.root.child 1).child 0) = ⊤ := bValue_of_not_mem _ h10
    have e1 : hooBValue ν₁ ρ τ₀ y ((Node.root.child 1).child 1) = ⊤ := bValue_of_not_mem _ h11
    rw [e0, e1]
    simp [τ₀]
  rw [hooNode_eq, descend_of_mem _ _ (root_mem_tree _), hn, descend_of_mem _ _ h1, hn',
    descend_of_not_mem _ _ h10]

/-- With the rewards `y_1 = 1` and `y_2 = 0`, the third node played is `(2, 0)`. -/
example (ν₁ ρ : ℝ) : hooNode ν₁ ρ τ₀ 2 ![1, 0] = (Node.root.child 0).child 0 :=
  hooNode_two ν₁ ρ _ (by simp)

/-- With the rewards `y_1 = 0` and `y_2 = 1`, the third node played is `(2, 2)`. -/
example (ν₁ ρ : ℝ) : hooNode ν₁ ρ τ₀ 2 ![0, 1] = (Node.root.child 1).child 0 :=
  hooNode_two_of_lt ν₁ ρ _ (by simp)

/-! ## B-values of an internal node -/

/-- The tree with the root and its two children. -/
def rootAndChildren : Finset (Node 2) := {Node.root, Node.root.child 0, Node.root.child 1}

/-- The values `u` with `2` at `(1, 0)`, `3` at `(1, 1)` and `r` at every other node. -/
noncomputable def threeValues (r : EReal) : Node 2 → EReal := fun a ↦
  if a = Node.root.child 0 then 2 else if a = Node.root.child 1 then 3 else r

/-- On the tree with the root and its two children, whose values are `2` and `3`, the children have
no child in the tree, so their B-values are their values, and the root's B-value is the smaller
of its value `r` and `max 2 3 = 3`. -/
theorem bValue_root_threeValues (r : EReal) :
    bValue rootAndChildren (threeValues r) Node.root = min r 3 := by
  have hB : ∀ k : Fin 2, bValue rootAndChildren (threeValues r) (Node.root.child k) =
      threeValues r (Node.root.child k) := by
    intro k
    rw [bValue_of_mem _ (by fin_cases k <;> decide),
      bValue_of_not_mem _ (by fin_cases k <;> decide),
      bValue_of_not_mem _ (by fin_cases k <;> decide), max_self, min_top_right]
  have h0 : threeValues r (Node.root.child 0) = 2 := by simp [threeValues]
  have h1 : threeValues r (Node.root.child 1) = 3 := by
    simp [threeValues, show Node.root.child (1 : Fin 2) ≠ Node.root.child 0 by decide]
  have hr : threeValues r Node.root = r := by
    simp [threeValues, show (Node.root : Node 2) ≠ Node.root.child 0 by decide,
      show (Node.root : Node 2) ≠ Node.root.child 1 by decide]
  rw [bValue_of_mem _ (by decide), hB 0, hB 1, h0, h1, hr,
    max_eq_right (by exact_mod_cast (by norm_num : (2 : ℝ) ≤ 3) : (2 : EReal) ≤ 3)]

/-- A root value `1` gives the root the B-value `1`, the first branch of the `min`. -/
example : bValue rootAndChildren (threeValues 1) Node.root = 1 := by
  rw [bValue_root_threeValues]
  exact min_eq_left (by exact_mod_cast (by norm_num : (1 : ℝ) ≤ 3))

/-- A root value `4` gives the root the B-value `3`, the larger B-value of its children, the second
branch of the `min`. -/
example : bValue rootAndChildren (threeValues 4) Node.root = 3 := by
  rw [bValue_root_threeValues]
  exact min_eq_right (by exact_mod_cast (by norm_num : (3 : ℝ) ≤ 4))

/-! ## Statistics below a node aggregate its descendants -/

/-- The nodes played in the first three rounds with the rules `τ₀`, when the second reward is at
most the first: `(1, 0)`, `(1, 1)` and `(2, 0)`, a strict descendant of `(1, 0)`. -/
theorem nodes_three (ν₁ ρ : ℝ) (y : Fin 3 → ℝ) (hy : y 1 ≤ y 0) :
    nodes ν₁ ρ τ₀ y = ![Node.root.child 0, Node.root.child 1, (Node.root.child 0).child 0] := by
  funext s
  fin_cases s
  · exact hooNode_zero ν₁ ρ τ₀ _
  · exact hooNode_one ν₁ ρ _
  · exact hooNode_two ν₁ ρ _ hy

/-- After the rewards `1`, `0` and `1/2`, the node `(2, 0)` played in round 3 is a strict
descendant of `(1, 0)` and of the root, and it counts for both: `(1, 0)` has two plays below it,
rounds 1 and 3, with average reward `3/4` and the finite U-value `3/4 + (log 3) ^ (1/2) + ν₁ ρ`,
and the root has three, with average reward `1/2`. The node `(2, 1)`, never played, has no play
below it and U-value `+∞`. -/
theorem statistics_three (ν₁ ρ : ℝ) :
    count (nodes ν₁ ρ τ₀ ![(1 : ℝ), 0, 1 / 2]) (Node.root.child 0) = 2 ∧
      mean (nodes ν₁ ρ τ₀ ![(1 : ℝ), 0, 1 / 2]) ![1, 0, 1 / 2] (Node.root.child 0) = 3 / 4 ∧
      uValue ν₁ ρ (nodes ν₁ ρ τ₀ ![(1 : ℝ), 0, 1 / 2]) ![1, 0, 1 / 2] (Node.root.child 0) =
        ((3 / 4 + (2 * Real.log 3 / 2) ^ (1 / 2 : ℝ) + ν₁ * ρ : ℝ) : EReal) ∧
      count (nodes ν₁ ρ τ₀ ![(1 : ℝ), 0, 1 / 2]) Node.root = 3 ∧
      mean (nodes ν₁ ρ τ₀ ![(1 : ℝ), 0, 1 / 2]) ![1, 0, 1 / 2] Node.root = 1 / 2 ∧
      count (nodes ν₁ ρ τ₀ ![(1 : ℝ), 0, 1 / 2]) ((Node.root.child 0).child 1) = 0 ∧
      uValue ν₁ ρ (nodes ν₁ ρ τ₀ ![(1 : ℝ), 0, 1 / 2]) ![1, 0, 1 / 2]
        ((Node.root.child 0).child 1) = ⊤ := by
  rw [nodes_three ν₁ ρ _ (by norm_num)]
  have hf0 : (Finset.univ.filter fun t ↦ IsDesc (Node.root.child 0)
      (![Node.root.child 0, Node.root.child 1, (Node.root.child 0).child 0] t)) = {0, 2} := by
    decide
  have hfr : (Finset.univ.filter fun t ↦ IsDesc Node.root
      (![Node.root.child 0, Node.root.child 1, (Node.root.child 0).child 0] t)) = Finset.univ := by
    decide
  have hc0 : count ![Node.root.child 0, Node.root.child 1, (Node.root.child 0).child 0]
      (Node.root.child 0) = 2 := by decide
  have hcr : count ![Node.root.child 0, Node.root.child 1, (Node.root.child 0).child 0]
      Node.root = 3 := by decide
  have hc01 : count ![Node.root.child 0, Node.root.child 1, (Node.root.child 0).child 0]
      ((Node.root.child 0).child 1) = 0 := by decide
  have hm0 : mean ![Node.root.child 0, Node.root.child 1, (Node.root.child 0).child 0]
      ![(1 : ℝ), 0, 1 / 2] (Node.root.child 0) = 3 / 4 := by
    rw [mean, hf0, hc0]
    norm_num [Finset.sum_pair]
  refine ⟨hc0, hm0, ?_, hcr, ?_, hc01, ?_⟩
  · rw [uValue, ite_eq_right (by rw [hc0]; exact two_ne_zero), hm0, hc0, EReal.coe_eq_coe_iff]
    norm_num [Node.child, Node.root]
  · rw [mean, hfr, hcr, Fin.sum_univ_three]
    norm_num
  · rw [uValue, ite_eq_left hc01]

/-! ## Facts of every run -/

/-- The nodes played are pairwise distinct, for every reward sequence. -/
example (ν₁ ρ : ℝ) (τ : ℕ → Node 2 → Fin 2) (y : ℕ → ℝ) (s t : ℕ)
    (h : (hooNode ν₁ ρ τ s fun i : Fin s ↦ y i) = hooNode ν₁ ρ τ t fun i : Fin t ↦ y i) :
    s = t :=
  hooNode_injective ν₁ ρ τ y h

/-- The node played is never the root. -/
example (ν₁ ρ : ℝ) (τ : ℕ → Node 2 → Fin 2) (n : ℕ) (y : Fin n → ℝ) (t : Fin n) :
    nodes ν₁ ρ τ y t ≠ Node.root :=
  hooNode_ne_root ν₁ ρ τ _ _

/-- After the rewards `(1, 0)`, the node `(1, 0)` of `𝒯_2` has its parent, the root, in `𝒯_2`. -/
example (ν₁ ρ : ℝ) : ∃ a ∈ tree (nodes ν₁ ρ τ₀ ![(1 : ℝ), 0]), ∃ k : Fin 2,
    Node.root.child 0 = a.child k :=
  exists_parent_mem_tree ν₁ ρ τ₀ _ (by rw [tree_two]; decide) (Node.child_ne_root _ _)

/-- In round 3 of the run with rewards `(1, 0)`, the B-value does not decrease from the root to the
next node of the path. -/
example (ν₁ ρ : ℝ) :
    hooBValue ν₁ ρ τ₀ ![(1 : ℝ), 0] Node.root ≤
      hooBValue ν₁ ρ τ₀ ![(1 : ℝ), 0]
        (nextChild (τ₀ 2) (hooBValue ν₁ ρ τ₀ ![(1 : ℝ), 0]) Node.root) :=
  hooBValue_le_nextChild ν₁ ρ τ₀ _ (root_mem_tree _)

/-! ## HOO as a strategy -/

section Strategy

open MeasureTheory ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (T : TreeOfCoverings X) (x : Node 2 → X)
  (hx : ∀ a, x a ∈ T.region a.1 a.2)

/-- For every point kernels, HOO is a strategy. -/
example (ν₁ ρ : ℝ) (τ : ℕ → Node 2 → Fin 2) (κ : PointKernels T) :
    ∃ π : Strategy X, ∀ t (η : Cslib.MachineLearning.OptimisticOptimization.History X t),
      π.kernel t η = hoo T ν₁ ρ τ κ t η :=
  exists_strategy_kernel_eq_hoo T ν₁ ρ τ κ

/-- The point of each round lies in the region of the node played, almost surely. -/
example (ν₁ ρ : ℝ) (τ : ℕ → Node 2 → Fin 2) (κ : PointKernels T) (t : ℕ)
    (η : Cslib.MachineLearning.OptimisticOptimization.History X t) :
    hoo T ν₁ ρ τ κ t η
      (T.region (hooNode ν₁ ρ τ t (rewards η)).1 (hooNode ν₁ ρ τ t (rewards η)).2) = 1 :=
  hoo_region T ν₁ ρ τ κ t η

/-- With a point chosen in advance in each region, HOO is a deterministic strategy. -/
example (ν₁ ρ : ℝ) (τ : ℕ → Node 2 → Fin 2) :
    (hooStrategy T ν₁ ρ τ (PointKernels.ofPoints x hx)).IsDeterministic :=
  hooStrategy_ofPoints_isDeterministic T ν₁ ρ τ x hx

/-- In round 3, after the rewards `1` and `0`, HOO with the rules `τ₀` and points chosen in advance
evaluates the point of the node `(2, 0)`. -/
example (ν₁ ρ : ℝ) (η : Cslib.MachineLearning.OptimisticOptimization.History X 2)
    (h0 : ((η 0).2 : ℝ) = 1) (h1 : ((η 1).2 : ℝ) = 0) :
    (hooStrategy T ν₁ ρ τ₀ (PointKernels.ofPoints x hx)).kernel 2 η =
      Measure.dirac (x ((Node.root.child 0).child 0)) := by
  rw [hooStrategy_kernel_apply, hoo, hooNode_two ν₁ ρ _ (by simp [rewards, h0, h1]),
    PointKernels.ofPoints, Kernel.deterministic_apply]

end Strategy

end CSLibExtTest.MachineLearning.OptimisticOptimization.HOO
