/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.PathwidthLayout
import MathlibExt.Combinatorics.SimpleGraph.SegmentGraphs
import Mathlib.Data.Fin.VecNotation

open SimpleGraph Finset

-- Two different optimal orders of the square force opposite diagonals. Neither
-- completion contains the other, so leastness without fixing the order would be false.
private abbrev square := fromRel (fun x y : Fin 4 => x.val % 2 ≠ y.val % 2)
private abbrev clockwise := Equiv.refl (Fin 4)
private abbrev reverseStart := (Equiv.swap (0 : Fin 4) 1).trans (Equiv.swap 2 3)

private lemma width_square : square.pathwidth = 2 := by
  apply Nat.le_antisymm
  · exact pathwidth_le_iff.mpr (hasPathwidthAtMost_iff_layout.mpr ⟨clockwise, by decide +kernel⟩)
  · exact (by decide +kernel : 2 ≤ square.minDegree).trans minDegree_le_pathwidth

example : square.pathwidth = 2 ∧ square.cliqueNum = 2 ∧
    square.layoutIntervalCompletion clockwise ≠ square.layoutIntervalCompletion reverseStart := by
  refine ⟨width_square, ?_, ?_⟩
  · obtain ⟨C, cl⟩ := square.exists_isNClique_cliqueNum
    have maxTwo : ∀ S : Finset (Fin 4), square.IsClique S → S.card ≤ 2 := by decide +kernel
    have edge : square.IsClique ({0, 1} : Finset (Fin 4)) := by decide
    have lower := edge.card_le_cliqueNum
    have target := cl.card_eq; have := maxTwo C cl.isClique
    have size : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
    omega
  · intro eq
    have hit : (square.layoutIntervalCompletion clockwise).Adj 0 2 := by decide +kernel
    have miss : ¬(square.layoutIntervalCompletion reverseStart).Adj 0 2 := by decide +kernel
    exact miss (eq ▸ hit)

example : (square.layoutIntervalCompletion clockwise).edgeFinset.card = 5 ∧
    (square.layoutIntervalCompletion reverseStart).edgeFinset.card = 5 ∧
    (square.layoutIntervalCompletion reverseStart).Adj 1 3 ∧
    ¬(square.layoutIntervalCompletion clockwise).Adj 1 3 ∧
    (square.layoutIntervalCompletion clockwise).cliqueNum = 3 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rw [cliqueNum_layoutIntervalCompletion]; decide +kernel

-- The bags {0,1,2}, {0,1,2}, {0,2,3} introduce several vertices at once and repeat
-- a bag; the layout theorem does not require a nice decomposition.
private def repeated : Fin 3 → Finset (Fin 4) := ![{0, 1, 2}, {0, 1, 2}, {0, 2, 3}]
example : square.IsPathDecomposition repeated ∧ ∀ t, (repeated t).card = 3 := by
  unfold IsPathDecomposition; decide +kernel

-- Three independent edges 03, 14, 25. With all left ends first, one bag has
-- size four. Pairing the endpoints consecutively gives optimal width one.
private abbrev pairs := fromRel (fun x y : Fin 6 => x.val + 3 = y.val)
private def pairedOrder : Fin 6 ≃ Fin 6 where
  toFun := ![0, 2, 4, 1, 3, 5]
  invFun := ![0, 3, 1, 4, 2, 5]
  left_inv := by decide
  right_inv := by decide

example : pairs.pathwidth = 1 ∧
    (pairs.layoutIntervalCompletion (Equiv.refl _)).cliqueNum = 4 ∧
    pairs.layoutIntervalCompletion pairedOrder = pairs := by
  refine ⟨Nat.le_antisymm ?_ ?_, ?_, ?_⟩
  · exact pathwidth_le_iff.mpr (hasPathwidthAtMost_iff_layout.mpr ⟨pairedOrder, by decide +kernel⟩)
  · exact (by decide +kernel : 1 ≤ pairs.minDegree).trans minDegree_le_pathwidth
  · rw [cliqueNum_layoutIntervalCompletion]; decide +kernel
  · ext x y
    exact (by decide +kernel : ∀ x y, (pairs.layoutIntervalCompletion pairedOrder).Adj x y ↔
      pairs.Adj x y) x y

-- Empty order: no bags and no frontier cuts. The numerical convention is zero.
example : (⊥ : SimpleGraph (Fin 0)).pathwidth = 0 := by
  apply Nat.eq_zero_of_le_zero; apply pathwidth_le_iff.mpr; apply hasPathwidthAtMost_iff_layout.mpr
  exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩

-- Subdivide each edge of the claw once. The resulting tree has treewidth at most one
-- but pathwidth two. Just before the second arm finishes, one arm is complete, one
-- half-finished and the last unfinished. Every such prefix has at least two live vertices.
private def hub : Fin 3 → Fin 7 := ![1, 2, 3]
private def tip : Fin 3 → Fin 7 := ![4, 5, 6]
private abbrev fork := fromRel (fun x y : Fin 7 => ∃ i, x = hub i ∧ (y = 0 ∨ y = tip i))

private lemma barrier (S : Finset (Fin 7)) (a b c : Fin 3) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (full : hub a ∈ S ∧ tip a ∈ S) (partialArm : hub b ∈ S ↔ tip b ∉ S)
    (unfinished : ¬(hub c ∈ S ∧ tip c ∈ S)) :
    2 ≤ (S.filter (fun x => ∃ y ∉ S, fork.Adj x y)).card := by
  exact (by decide +kernel : ∀ (S : Finset (Fin 7)) (a b c : Fin 3), a ≠ b → b ≠ c → a ≠ c →
    hub a ∈ S ∧ tip a ∈ S → (hub b ∈ S ↔ tip b ∉ S) → ¬(hub c ∈ S ∧ tip c ∈ S) →
    2 ≤ (S.filter (fun x => ∃ y ∉ S, fork.Adj x y)).card)
      S a b c ab bc ac full partialArm unfinished

private lemma fork_lower (e : Fin 7 ≃ Fin 7) : ∃ i, 2 ≤ (fork.layoutFrontier e i).card := by
  let finish (a : Fin 3) := max (e (hub a)) (e (tip a))
  have adjDiff (a b : Fin 3) (ne : a ≠ b) : finish a ≠ finish b := by
    have dis := (by decide : ∀ a b : Fin 3, a ≠ b → hub a ≠ hub b ∧ tip a ≠ tip b ∧
      hub a ≠ tip b ∧ tip a ≠ hub b) a b ne
    dsimp [finish]; rcases max_choice (e (hub a)) (e (tip a)) with h | h <;>
      rcases max_choice (e (hub b)) (e (tip b)) with g | g <;> rw [h, g] <;> simp_all
  have inj : Function.Injective finish := fun _ _ eq => by_contra (fun ne => adjDiff _ _ ne eq)
  obtain ⟨a, b, c, first, last⟩ := (by decide +kernel : ∀ f : Fin 3 → Fin 7,
    Function.Injective f → ∃ a b c, f a < f b ∧ f b < f c) finish inj
  let S := univ.filter (fun x => e x < finish b)
  have mem (v) : v ∈ S ↔ e v < finish b := by simp [S]
  have hit := barrier S a b c (fun eq => first.ne (congrArg finish eq))
    (fun eq => last.ne (congrArg finish eq)) (fun eq => (first.trans last).ne (congrArg finish eq))
    ⟨(mem _).mpr ((le_max_left ..).trans_lt first), (mem _).mpr ((le_max_right ..).trans_lt first)⟩
  have uneq := e.injective.ne ((by decide : ∀ b, hub b ≠ tip b) b)
  have mid : hub b ∈ S ↔ tip b ∉ S := by
    rw [mem, mem]; dsimp [finish]
    rcases lt_or_gt_of_ne uneq with h | h <;> simp [h, h.le]
  have rest : ¬(hub c ∈ S ∧ tip c ∈ S) := by
    rintro ⟨h, t⟩; exact last.not_ge (max_le ((mem _).mp h).le ((mem _).mp t).le)
  have eq : S.filter (fun x => ∃ y ∉ S, fork.Adj x y) = fork.layoutFrontier e (finish b) := by
    ext v; simp [layoutFrontier, mem, and_comm, S]
  exact ⟨finish b, eq ▸ hit mid rest⟩

example : fork.HasTreewidthAtMost 1 ∧ fork.pathwidth = 2 := by
  have tree : fork.IsTree := by
    apply (isTree_iff_connected_and_card).mpr; constructor
    · apply fork.connected_iff_exists_forall_reachable.mpr; refine ⟨0, fun v => ?_⟩
      obtain rfl | adj | ⟨w, a, b⟩ := (by decide : ∀ v, 0 = v ∨ fork.Adj 0 v ∨
        ∃ w, fork.Adj 0 w ∧ fork.Adj w v) v
      · exact .rfl
      · exact adj.reachable
      · exact a.reachable.trans b.reachable
    · rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card]; decide +kernel
  refine ⟨tree.hasTreewidthAtMost_one, Nat.le_antisymm ?_ ?_⟩
  · let e : Fin 7 ≃ Fin 7 := {
      toFun := ![2, 1, 3, 5, 0, 4, 6]
      invFun := ![4, 1, 0, 2, 5, 3, 6]
      left_inv := by decide
      right_inv := by decide }
    exact pathwidth_le_iff.mpr (hasPathwidthAtMost_iff_layout.mpr ⟨e, by decide +kernel⟩)
  · have decomp := pathwidth_le_iff.mp (le_rfl : fork.pathwidth ≤ _)
    obtain ⟨e, bound⟩ := hasPathwidthAtMost_iff_layout.mp decomp
    obtain ⟨i, large⟩ := fork_lower e; exact large.trans (bound i)

-- The endpoint predicate represents exactly the existing indexed intersection graph.
example {V : Type*} (H : SimpleGraph V) (l r : V → ℝ) : H.IsIntervalRepresentation l r ↔
    (∀ v, l v ≤ r v) ∧ H = intersectionGraph (fun v ↦ Set.Icc (l v) (r v)) := by
  constructor
  · rintro ⟨valid, adj⟩; refine ⟨valid, ?_⟩; ext x y; rw [intersectionGraph_adj]
    exact ⟨fun h ↦ ⟨h.ne, (adj x y h.ne).mp h⟩, fun h ↦ (adj x y h.1).mpr h.2⟩
  · rintro ⟨valid, rfl⟩; refine ⟨valid, fun x y ne ↦ ?_⟩
    rw [intersectionGraph_adj]; exact ⟨And.right, fun h ↦ ⟨ne, h⟩⟩
