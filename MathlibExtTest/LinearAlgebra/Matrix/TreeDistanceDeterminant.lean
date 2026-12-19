/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.TreeDistanceDeterminant
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormDet

/-!
# Small tests for the Graham–Pollak distance determinant

The path and the star on four vertices have different diameters but the same distance
determinant. The triangle gives the wrong determinant for a three-vertex tree.
All three determinants are computed from graph distances, without the general theorem.
-/

namespace SimpleGraph.DistanceDeterminantExamples

/- The integer matrix of shortest-path distances in `G`. -/
private noncomputable def distanceMatrix {V : Type*} (G : SimpleGraph V) : Matrix V V ℤ :=
  Matrix.of fun i j ↦ (G.dist i j : ℤ)

private theorem pathFour_isTree : (pathGraph 4).IsTree := isTree_pathGraph_add_one 3

private theorem starFour_isTree : (starGraph (0 : Fin 4)).IsTree := isTree_starGraph 0

/- The two-edge walk supplies the upper bound; distinct nonneighbors rule out `0` and `1`. -/
private theorem dist_eq_two_via {V : Type*} {G : SimpleGraph V} {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hne : x ≠ z) (hnadj : ¬ G.Adj x z) :
    G.dist x z = 2 := by
  let p : G.Walk x z := .cons hxy (.cons hyz .nil)
  have upper : G.dist x z ≤ 2 := dist_le p
  have lower := p.reachable.one_lt_dist_of_ne_of_not_adj hne hnadj
  omega

private theorem pathFour_dist (i j : Fin 4) : (pathGraph 4).dist i j = Nat.dist i.val j.val := by
  wlog hij : i ≤ j generalizing i j
  · rw [dist_comm, Nat.dist_comm]
    exact this j i (le_of_not_ge hij)
  have a01 : (pathGraph 4).Adj 0 1 := pathGraph_adj.mpr (by decide)
  have a12 : (pathGraph 4).Adj 1 2 := pathGraph_adj.mpr (by decide)
  have a23 : (pathGraph 4).Adj 2 3 := pathGraph_adj.mpr (by decide)
  have d02 := dist_eq_two_via a01 a12 (by decide) (by rw [pathGraph_adj]; decide)
  have d13 := dist_eq_two_via a12 a23 (by decide) (by rw [pathGraph_adj]; decide)
  have d03 : (pathGraph 4).dist 0 3 = 3 := by
    have step := pathFour_isTree.dist_eq_dist_add_one_of_adj 0 a23
    have lower := pathFour_isTree.connected.one_lt_dist_of_ne_of_not_adj
      (u := 0) (v := 3) (by decide) (by rw [pathGraph_adj]; decide)
    omega
  fin_cases i <;> fin_cases j <;> first
    | exact dist_self
    | exact dist_eq_one_iff_adj.mpr a01
    | exact dist_eq_one_iff_adj.mpr a12
    | exact dist_eq_one_iff_adj.mpr a23
    | exact d02 | exact d13 | exact d03
    | exact False.elim ((by decide : ¬ _) hij)

private theorem starFour_dist (i j : Fin 4) :
    (starGraph (0 : Fin 4)).dist i j = (if i = j then 0 else if i = 0 ∨ j = 0 then 1 else 2) := by
  split_ifs with heq hcenter
  · subst j; exact dist_self
  · exact dist_eq_one_iff_adj.mpr (starGraph_adj.mpr ⟨heq, hcenter⟩)
  · push Not at hcenter
    exact dist_eq_two_via (starGraph_center_adj' hcenter.1.symm)
      (starGraph_center_adj hcenter.2.symm) heq (by simp [hcenter.1, hcenter.2])

/- A graph isomorphism would have to preserve the distance between the path's endpoints. -/
private theorem pathFour_not_iso_starFour : ¬ Nonempty (pathGraph 4 ≃g starGraph (0 : Fin 4)) := by
  rintro ⟨f⟩
  have h := f.dist_eq 0 3
  rw [starFour_dist, pathFour_dist] at h
  split_ifs at h <;> exact (by decide : ¬ _) h

private theorem pathFour_matrix : distanceMatrix (pathGraph 4) =
    !![0, 1, 2, 3; 1, 0, 1, 2; 2, 1, 0, 1; 3, 2, 1, 0] := by
  ext i j
  simp only [distanceMatrix, Matrix.of_apply, pathFour_dist]
  fin_cases i <;> fin_cases j <;> decide

private theorem starFour_matrix : distanceMatrix (starGraph (0 : Fin 4)) =
    !![0, 1, 1, 1; 1, 0, 2, 2; 1, 2, 0, 2; 1, 2, 2, 0] := by
  ext i j
  simp only [distanceMatrix, Matrix.of_apply, starFour_dist]
  fin_cases i <;> fin_cases j <;> decide

private theorem pathFour_det : (distanceMatrix (pathGraph 4)).det = -12 := by
  rw [pathFour_matrix]
  eval_det

private theorem starFour_det : (distanceMatrix (starGraph (0 : Fin 4))).det = -12 := by
  rw [starFour_matrix]
  eval_det

private theorem triangle_not_isTree : ¬ (⊤ : SimpleGraph (Fin 3)).IsTree := by
  intro ht
  have h := ht.card_edgeFinset
  rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at h
  exact (by decide : ¬ (Nat.choose 3 2 + 1 = 3)) h

private theorem triangle_matrix : distanceMatrix (⊤ : SimpleGraph (Fin 3)) =
    !![0, 1, 1; 1, 0, 1; 1, 1, 0] := by
  ext i j
  simp only [distanceMatrix, Matrix.of_apply, dist_top]
  fin_cases i <;> fin_cases j <;> decide

private theorem triangle_det : (distanceMatrix (⊤ : SimpleGraph (Fin 3))).det = 2 := by
  rw [triangle_matrix]
  eval_det

/- At order three the tree formula predicts `4`, not the triangle's `2`. -/
private theorem triangle_det_ne_tree_value :
    (distanceMatrix (⊤ : SimpleGraph (Fin 3))).det ≠ -((3 : ℤ) - 1) * (-2 : ℤ) ^ (3 - 2 : ℕ) := by
  rw [triangle_det]
  decide

-- Apply the general theorem independently of the concrete determinant evaluations above.
example : (distanceMatrix (pathGraph 4)).det = (distanceMatrix (starGraph (0 : Fin 4))).det := by
  exact (pathFour_isTree.det_distMatrix (by decide)).trans
    (starFour_isTree.det_distMatrix (by decide)).symm

-- At the smallest admitted order the exponent is zero.
example : (distanceMatrix (pathGraph 2)).det = -1 := by
  have h := (isTree_pathGraph_add_one 1).det_distMatrix (by decide)
  simpa [distanceMatrix] using h

end SimpleGraph.DistanceDeterminantExamples
