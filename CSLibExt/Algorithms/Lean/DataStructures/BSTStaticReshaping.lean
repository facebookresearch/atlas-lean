/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree.StaticCosts
import Mathlib.Data.List.Sort

/-!
# A static upper bound for the optimal BST cost

We use the single-pointer access model of John Iacono, *In pursuit of the dynamic
optimality conjecture*, §1 (<https://arxiv.org/abs/1306.0207>), with a unit charge
per request. The forward sweep follows the Tree-to-Vine phase of Quentin F. Stout
and Bette L. Warren, *Tree Rebalancing in Optimal Time and Space*, CACM 29(9),
1986, p. 904, Figure 2 (<https://web.eecs.umich.edu/~qstout/pap/CACM86.pdf>).
To change the shape of a fixed-key BST, sweep both trees to the same right-spine
cursor, then run the target's sweep backward using legal moves and rotations.
Choosing the target by splitting the sorted keys at their median gives the static bound.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.BinarySearchTree.AccessModel

private theorem inorder_eq_finRange {n : ℕ} (start : Tree n) :
    inorder start.tree = List.finRange n :=
  (ordered_inorder start.ordered).eq_of_mem_iff (List.sortedLT_finRange n).pairwise fun key =>
    iff_of_true (mem_inorder.mpr (start.full key)) (List.mem_finRange key)

private theorem numNodes_eq_keyCount {n : ℕ} (start : Tree n) : start.tree.numNodes = n := by
  rw [numNodes_eq_length_inorder, inorder_eq_finRange, List.length_finRange]

-- At the right end of a flattened subtree, all its earlier keys are right frames,
-- from last to first, followed by the context that was outside the subtree.
private def spineEnd {n : ℕ} (ctx : List (Frame n)) (keys : List (Fin n)) : Option (Cursor n) :=
  match keys.reverse with
  | [] => none
  | k :: ks => some ⟨k, .nil, .nil, ks.map (fun p => .right p .nil) ++ ctx⟩

private theorem spineEnd_cons {n : ℕ} (ctx : List (Frame n)) (k : Fin n)
    {keys : List (Fin n)} (h : keys ≠ []) :
    spineEnd ctx (k :: keys) = spineEnd (.right k .nil :: ctx) keys := by
  have hrev : keys.reverse ≠ [] := by simpa using h
  cases he : keys.reverse with
  | nil => exact (hrev he).elim
  | cons p ps => simp [spineEnd, List.reverse_cons, he, List.append_assoc]

private theorem append_walk {n : ℕ} {s u t : Cursor n} {ops more : List Primitive}
    {vs ws : List (Fin n)} (h : Walk ops s u vs) (h' : Walk more u t ws) :
    ∃ visits, Walk (ops ++ more) s t visits := by
  induction h with
  | nil => exact ⟨ws, h'⟩
  | cons step _ ih =>
    obtain ⟨visits, walk⟩ := ih h'
    exact ⟨_ :: visits, .cons step walk⟩

-- Nodes off the right spine of the current (unprocessed) subtree.
private def offSpine {n : ℕ} : BinaryTree (Fin n) → ℕ
  | .nil => 0
  | .node _ l r => l.numNodes + offSpine r

private theorem offSpine_le_numNodes {n : ℕ} (t : BinaryTree (Fin n)) :
    offSpine t ≤ t.numNodes := by
  induction t with
  | nil => rfl
  | node k l r _ ih =>
    simp only [offSpine, BinaryTree.numNodes]
    omega

-- Pay twice for each node off the spine, and once for each node other than the focus.
private def sweepBudget {n : ℕ} (l r : BinaryTree (Fin n)) : ℕ :=
  2 * (l.numNodes + offSpine r) + l.numNodes + r.numNodes

private theorem sweepBudget_le {n : ℕ} (l r : BinaryTree (Fin n)) :
    sweepBudget l r ≤ 3 * (l.numNodes + r.numNodes) := by
  have := offSpine_le_numNodes r
  unfold sweepBudget
  omega

private theorem sweep {n : ℕ} (k : Fin n) (l r : BinaryTree (Fin n)) (ctx : List (Frame n)) :
    ∃ e ops back vs ws, spineEnd ctx (inorder (.node k l r)) = some e ∧
      Walk ops ⟨k, l, r, ctx⟩ e vs ∧ Walk back e ⟨k, l, r, ctx⟩ ws ∧
      ops.length ≤ sweepBudget l r ∧ back.length = ops.length := by
  cases l with
  | nil =>
    cases r with
    | nil =>
      exact ⟨_, [], [], [k], [k], rfl, .nil _, .nil _, Nat.zero_le _, rfl⟩
    | node p b c =>
      obtain ⟨e, ops, back, vs, _, endpoint, forward, backward, budget, length⟩ :=
        sweep p b c (.right k .nil :: ctx)
      obtain ⟨ws, inverse⟩ := append_walk backward (.cons .parentOfRight (.nil _))
      refine ⟨e, .right :: ops, back ++ [.parent], k :: vs, ws, ?_,
        .cons .right forward, inverse, ?_, ?_⟩
      · rw [inorder_node, inorder_nil, List.nil_append, spineEnd_cons]
        · exact endpoint
        · simp
      · simp only [List.length_cons, sweepBudget, BinaryTree.numNodes, offSpine] at budget ⊢
        omega
      · simp [length]
  | node p a b =>
    obtain ⟨e, ops, back, vs, _, endpoint, forward, backward, budget, length⟩ :=
      sweep p a (.node k b r) ctx
    -- To undo the rotation, focus the old parent and promote it, rather than
    -- rotating at the current focus (which would use a different edge).
    obtain ⟨ws, inverse⟩ := append_walk backward
      (.cons .right (.cons .rotateRightChild (.nil _)))
    refine ⟨e, .left :: .rotate :: ops, back ++ [.right, .rotate], k :: p :: vs, ws, ?_,
      .cons .left (.cons .rotateLeftChild forward), inverse, ?_, ?_⟩
    · simpa only [inorder_node, List.append_assoc, List.cons_append] using endpoint
    · simp only [List.length_cons, sweepBudget, BinaryTree.numNodes, offSpine] at budget ⊢
      omega
    · simp [length]
termination_by sweepBudget l r
decreasing_by
  all_goals simp only [sweepBudget, BinaryTree.numNodes, offSpine]; omega

private theorem reshape_of_inorder_eq {n : ℕ} {start target : BinaryTree (Fin n)}
    (hne : start ≠ .nil) (hsame : inorder start = inorder target) :
    ∃ (s t : Cursor n) (ops : List Primitive) (visits : List (Fin n)),
      s.parents = [] ∧ t.parents = [] ∧ s.tree = start ∧ t.tree = target ∧
      Walk ops s t visits ∧ ops.length ≤ 6 * (start.numNodes - 1) := by
  have hsize : start.numNodes = target.numNodes := by
    rw [numNodes_eq_length_inorder, numNodes_eq_length_inorder, hsame]
  cases start with
  | nil => exact (hne rfl).elim
  | node k l r =>
    cases target with
    | nil => simp at hsame
    | node p a b =>
      obtain ⟨e, ops, _, _, _, first, forward, _, hforward, _⟩ := sweep k l r []
      obtain ⟨f, next, back, _, _, last, _, backward, hnext, hback⟩ := sweep p a b []
      have hef : e = f := Option.some.inj (first.symm.trans (hsame ▸ last))
      subst f
      obtain ⟨visits, walk⟩ := append_walk forward backward
      have hlr := sweepBudget_le l r
      have hab := sweepBudget_le a b
      refine ⟨_, _, ops ++ back, visits, rfl, rfl, rfl, rfl, walk, ?_⟩
      simp only [BinaryTree.numNodes, List.length_append] at hsize ⊢
      omega

private theorem tree_ne_nil {n : ℕ} (start : Tree n) : start.tree ≠ .nil := by
  have hmem := start.full ⟨0, start.positive⟩
  exact fun h => mem_nil.mp (h ▸ hmem)

/-- Any two full strict BSTs on the same `n` keys admit a root-to-root reshaping walk in at most
`6 * (n - 1)` primitive operations. Both sweeps count pointer moves as well as rotations. -/
theorem reshapesWithin_six_mul_pred {n : ℕ} (start target : Tree n) :
    ReshapesWithin start target (6 * (n - 1)) := by
  obtain ⟨s, t, ops, visits, hs, ht, st, tt, walk, bound⟩ :=
    reshape_of_inorder_eq (tree_ne_nil start)
      ((inorder_eq_finRange start).trans (inorder_eq_finRange target).symm)
  exact ⟨s, t, ops, visits, hs, ht, st, tt, walk, numNodes_eq_keyCount start ▸ bound⟩

-- For a height budget `h`, fewer than `2^h` entries fit. Splitting at the
-- middle key leaves fewer than `2^(h-1)` entries on each side.
private theorem exists_inorder_height_le {n : ℕ} (xs : List (Fin n)) {h : ℕ}
    (hlen : xs.length < 2 ^ h) :
    ∃ t : BinaryTree (Fin n), inorder t = xs ∧ t.height ≤ h := by
  induction h generalizing xs with
  | zero =>
    have hn : xs.length = 0 := Nat.lt_one_iff.mp (by simpa using hlen)
    exact ⟨.nil, (List.eq_nil_of_length_eq_zero hn).symm, Nat.le_refl _⟩
  | succ h ih =>
    have split := List.take_append_drop (xs.length / 2) xs
    have hdrop := List.length_drop (i := xs.length / 2) (l := xs)
    rw [Nat.two_pow_succ] at hlen
    cases hd : xs.drop (xs.length / 2) with
    | nil =>
      have hn : xs.length = 0 := by rw [hd, List.length_nil] at hdrop; omega
      exact ⟨.nil, (List.eq_nil_of_length_eq_zero hn).symm, Nat.zero_le _⟩
    | cons k right =>
      rw [hd, List.length_cons] at hdrop
      have hl : (xs.take (xs.length / 2)).length < 2 ^ h := by
        rw [List.length_take]
        omega
      have hr : right.length < 2 ^ h := by omega
      obtain ⟨l, il, bl⟩ := ih _ hl
      obtain ⟨r, ir, br⟩ := ih _ hr
      refine ⟨.node k l r, ?_, Nat.succ_le_succ (Nat.max_le.mpr ⟨bl, br⟩)⟩
      rw [inorder_node, il, ir, ← hd, split]

private theorem numNodes_lt_pow_height {n : ℕ} (tree : BinaryTree (Fin n)) :
    tree.numNodes < 2 ^ tree.height := by
  induction tree with
  | nil => simp
  | node _ l r il ir =>
    have hl := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_left l.height r.height)
    have hr := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_right l.height r.height)
    rw [BinaryTree.numNodes, BinaryTree.height, Nat.two_pow_succ]
    omega

/-- From any full strict BST on `n > 0` keys, a root-to-root walk of at most `6 * (n - 1)`
primitive operations reaches a strict BST of height `n.log2 + 1`, counting nodes. -/
theorem exists_balanced_reshape {n : ℕ} (start : Tree n) :
    ∃ target : Tree n, target.tree.height = n.log2 + 1 ∧
      ReshapesWithin start target (6 * (n - 1)) := by
  obtain ⟨shape, hshape, hheight⟩ := exists_inorder_height_le (List.finRange n)
    (by simpa only [List.length_finRange] using Nat.lt_log2_self (n := n))
  have hn : shape.numNodes = n := by rw [numNodes_eq_length_inorder, hshape, List.length_finRange]
  have hlt := numNodes_lt_pow_height shape
  rw [hn, ← Nat.log2_lt (Nat.ne_of_gt start.positive)] at hlt
  obtain ⟨s, t, ops, visits, hs, ht, st, tt, walk, bound⟩ :=
    reshape_of_inorder_eq (tree_ne_nil start) ((inorder_eq_finRange start).trans hshape.symm)
  obtain ⟨target, eq⟩ := walk.preservesTree start st
  exact ⟨target, by rw [← eq, tt]; exact le_antisymm hheight (Nat.succ_le_of_lt hlt),
    s, t, ops, visits, hs, ht, st, eq, walk, numNodes_eq_keyCount start ▸ bound⟩

/-- From any strict tree on the `n > 0` keys, there is a root-to-root reshaping walk to
 a tree whose edge height is at most `Nat.log2 n`. Here `BinaryTree.height` counts nodes.
 One right-vine sweep uses at most `n - 1` right advances and `n - 1` pairs of one left
 move and one rotation. Both sweeps meet at the last key of the same vine; reversing the
 target's sweep uses one parent move per right advance and a right move plus a rotation
 per pair. Thus both sweeps together take at most `6 * (n - 1)` primitive operations. -/
theorem exists_log_height_reshape {n : ℕ} (start : Tree n) :
    ∃ target : Tree n, target.tree.height ≤ Nat.log2 n + 1 ∧
      ReshapesWithin start target (6 * (n - 1)) := by
  obtain ⟨target, height, reshape⟩ := exists_balanced_reshape start
  exact ⟨target, height.le, reshape⟩

/-- If `cost` is the offline minimum from the given initial tree on the `n > 0` keys, it is
 at least the number `m` of requests and at most `m * (Nat.log2 n + 1) + 6 * (n - 1)`.
 Both inequalities include one unit per request. The additive budget is uniform in the
 initial tree and the request list. The exact empty-list cost is proved separately in
 `isOfflineMinimum_nil_iff`. -/
theorem isOfflineMinimum_static_bounds {n : ℕ} {start : Tree n}
    {requests : List (Fin n)} {cost : ℕ} (h : IsOfflineMinimum start requests cost) :
    requests.length ≤ cost ∧ cost ≤ requests.length * (Nat.log2 n + 1) + 6 * (n - 1) := by
  obtain ⟨_, _, legal⟩ := h.1
  obtain ⟨target, height, reshape⟩ := exists_log_height_reshape start
  exact ⟨legal.length_le_cost, (h.le_of_reshapesWithin reshape).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left requests.length height) _)⟩

end Cslib.Algorithms.Lean.BinarySearchTree.AccessModel
