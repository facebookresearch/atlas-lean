/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Tree.GeneralizedNNIBounds
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Generalized interchanges on a four-label path

Swapping the first two labels, then the last two labels, replaces both pendant splits while
preserving the middle split. Compute the split distance from the labels and exhibit the moves.
-/

namespace MathlibExtTest.Combinatorics.Tree.GeneralizedNNIBounds

open SimpleGraph SimpleGraph.NodeLabeledTree Finset
open scoped symmDiff

private abbrev V := Fin 4
private abbrev path := pathGraph 4
private def ordered (e : Equiv.Perm V) : Tree V :=
  ⟨path.comap e, (Iso.comap e path).isTree_iff.mpr (isTree_pathGraph_add_one 3)⟩

private def gap (x y : V) : ℕ := (x.val - y.val) + (y.val - x.val)

private lemma path_distance (x y : V) : path.dist x y = gap x y := by
  have ht : path.IsTree := isTree_pathGraph_add_one 3
  have shortest {u v : V} (p : path.Walk u v) (hp : p.IsPath) : path.dist u v = p.length := by
    obtain ⟨q, hq⟩ := ht.connected.exists_walk_length_eq_dist u v
    have eq := (ht.isAcyclic.subsingleton_path u v).allEq (⟨p, hp⟩ : path.Path u v)
      ⟨q, q.isPath_of_length_eq_dist hq⟩
    exact hq.symm.trans (congrArg (fun z : path.Path u v ↦ z.val.length) eq.symm)
  have e01 : path.Adj (0 : V) 1 := by decide
  have e12 : path.Adj (1 : V) 2 := by decide
  have e23 : path.Adj (2 : V) 3 := by decide
  have d02 := shortest (.cons e01 (.cons e12 .nil)) (by
    rw [Walk.isPath_def]
    change ([0, 1, 2] : List V).Nodup; decide)
  have d13 := shortest (.cons e12 (.cons e23 .nil)) (by
    rw [Walk.isPath_def]
    change ([1, 2, 3] : List V).Nodup; decide)
  have d03 := shortest (.cons e01 (.cons e12 (.cons e23 .nil))) (by
    rw [Walk.isPath_def]
    change ([0, 1, 2, 3] : List V).Nodup; decide)
  simp only [Walk.length_cons, Walk.length_nil] at d02 d13 d03
  fin_cases x <;> fin_cases y <;>
    first | exact dist_self | exact dist_eq_one_iff_adj.mpr (by decide)
          | exact d02 | exact d13 | exact d03
          | exact dist_comm.trans d02 | exact dist_comm.trans d13 | exact dist_comm.trans d03

private def cut (e : Equiv.Perm V) (x y : V) : Sym2 (Finset V) :=
  s(univ.filter (fun z ↦ gap (e z) (e x) < gap (e z) (e y)),
    univ.filter (fun z ↦ gap (e z) (e y) < gap (e z) (e x)))

private def cutList (e : Equiv.Perm V) : Finset (Sym2 (Finset V)) :=
  {cut e (e.symm 0) (e.symm 1), cut e (e.symm 1) (e.symm 2), cut e (e.symm 2) (e.symm 3)}

private lemma cuts (e : Equiv.Perm V) : splits (ordered e) = cutList e := by
  classical
  have ed (x y : V) : edgeSplit (ordered e) s(x, y) = cut e x y := by
    have d (z u : V) : (ordered e).val.dist z u = gap (e z) (e u) :=
      ((Iso.comap e path).dist_eq z u).symm.trans (path_distance _ _)
    change s(univ.filter _, univ.filter _) = _
    simp only [cut, d]
  have edges (x y : V) : (ordered e).val.Adj (e.symm x) (e.symm y) ↔ path.Adj x y := by
    simp [ordered, comap_adj]
  ext p; rw [mem_splits_iff]; constructor
  · rintro ⟨z, hz, rfl⟩; induction z using Sym2.inductionOn with | _ x y =>
    obtain ⟨x, rfl⟩ := e.symm.surjective x; obtain ⟨y, rfl⟩ := e.symm.surjective y
    have h := (edges x y).mp hz
    fin_cases x <;> fin_cases y <;> norm_num [pathGraph_adj] at h <;>
      solve | simp [ed, cutList] | rw [Sym2.eq_swap, ed]; simp [cutList]
  · intro h; simp only [cutList, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl
    all_goals exact ⟨_, (edges _ _).mpr (by decide), ed _ _⟩

private abbrev leftSwap : Equiv.Perm V := Equiv.swap 0 1
private abbrev bothSwaps : Equiv.Perm V := leftSwap.trans (Equiv.swap 2 3)
private abbrev original := ordered (Equiv.refl V)
private abbrev middle := ordered leftSwap
private abbrev finalPath := ordered bothSwaps

private lemma first_move : InterchangesAt original.val middle.val 0 1 := by
  constructor <;> simp only [original, middle, ordered, comap_adj, pathGraph_adj] <;> decide

private lemma second_move : InterchangesAt middle.val finalPath.val 2 3 := by
  constructor <;> simp only [middle, finalPath, ordered, comap_adj, pathGraph_adj] <;> decide

private lemma at_most_one {S T : Tree V} {a b : V} (h : InterchangesAt S.val T.val a b) :
    gnniDist S T ≤ 1 := by
  apply edist_le_one_iff_adj_or_eq.mpr
  by_cases e : S = T
  · exact Or.inr e
  · exact Or.inl ⟨e, a, b, h⟩

example : rfDist original finalPath = 4 ∧ gnniDist original finalPath = 2 := by
  have counted : (cutList (Equiv.refl V) ∆ cutList bothSwaps).card = 4 := by decide
  have rf : rfDist original finalPath = 4 := by
    apply Eq.trans _ counted; unfold rfDist; apply congrArg Finset.card
    ext p; simp only [mem_symmDiff, cuts]
  refine ⟨rf, le_antisymm ?_ ?_⟩
  · have h := (@SimpleGraph.edist_triangle _ (interchangeGraph V) original middle finalPath).trans
      (add_le_add (at_most_one first_move) (at_most_one second_move))
    exact h
  · have h := (gnniDist_rf_bounds original finalPath).1
    rw [rf] at h; generalize gnniDist original finalPath = d at h ⊢
    induction d using ENat.recTopCoe with
    | top => simp
    | coe n =>
      have hn : 4 ≤ 2 * n := by exact_mod_cast h
      exact_mod_cast (show 2 ≤ n by omega)

-- Moving the center of a five-vertex star transfers three branches in the same move.
-- Every vertex has a fixed label, so the two stars are distinct even though isomorphic.
private def star (r : Fin 5) : Tree (Fin 5) := ⟨starGraph r, isTree_starGraph r⟩

example : gnniDist (star 0) (star 1) = 1 ∧ rfDist (star 0) (star 1) = 2 := by
  have ne : star 0 ≠ star 1 := by
    intro eq
    have h : (star 0).val.Adj 0 2 := by simp [star, starGraph_adj]
    rw [eq] at h; norm_num [star, starGraph_adj] at h
  have move : InterchangesAt (star 0).val (star 1).val 0 1 := by
    constructor
    · norm_num [star, starGraph_adj]
    · norm_num [star, starGraph_adj]
    · intro x hx hx' y hy hy'; simp [star, starGraph_adj, hx, hx', hy, hy']
    · intro x hx hx'; right; simp [star, starGraph_adj, hx, hx', Ne.symm hx, Ne.symm hx']
  have d : gnniDist (star 0) (star 1) = 1 := edist_eq_one_iff_adj.mpr ⟨ne, 0, 1, move⟩
  refine ⟨d, ?_⟩
  obtain ⟨lo, _, hi⟩ := gnniDist_rf_bounds (star 0) (star 1)
  have h := hi ne; rw [d] at lo h
  have lb : 1 < rfDist (star 0) (star 1) := by exact_mod_cast h
  have ub : rfDist (star 0) (star 1) ≤ 2 := by simpa using lo
  omega

example : gnniDist original original = 0 ∧ rfDist original original = 0 := by
  simp [gnniDist, rfDist]

end MathlibExtTest.Combinatorics.Tree.GeneralizedNNIBounds
