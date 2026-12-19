/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.SubsetWalkReconstruction
import Mathlib.Tactic.FinCases

/-!
# Tests for reconstruction from subset-walk counts

On the labelled path `0 — 1 — 2`, the endpoint singleton has full walk rank, while the centre
singleton and the whole vertex set both have corank one. Closing the path into a triangle first
changes a centre-target count at length two. The four-vertex collision tests the sharpness of
the rank threshold for labelled recovery, not for recovery up to isomorphism.
-/

namespace WalkRecovery

open Matrix SimpleGraph SimpleGraph.WalkReconstruction

/-- The column convention counts walks starting in row `i` and ending in the prescribed set. -/
private lemma walks_apply_eq_sum_card {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (i j : Fin n) :
    G.subsetWalkMatrix S i j =
      ∑ v ∈ S, (Fintype.card {p : G.Walk i v | p.length = j.val} : ℝ) := by
  simp [subsetWalkMatrix, mulVec, dotProduct, mul_ite, adjMatrix_pow_apply_eq_card_walk]

private lemma pathThree_adjMatrix :
    (pathGraph 3).adjMatrix ℝ = !![0, 1, 0; 1, 0, 1; 0, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [adjMatrix_apply, pathGraph_adj]

private lemma pathThree_columns (x : Fin 3 → ℝ) :
    (fun i j : Fin 3 ↦ ((((pathGraph 3).adjMatrix ℝ) ^ j.val) *ᵥ x) i) =
      !![x 0, x 1, x 0 + x 2; x 1, x 0 + x 2, 2 * x 1; x 2, x 1, x 0 + x 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pathThree_adjMatrix, pow_two, Matrix.mul_apply, mulVec, dotProduct,
      Fin.sum_univ_three]

private lemma pathThree_walks (S : Finset (Fin 3)) :
    (pathGraph 3).subsetWalkMatrix S =
      let x := fun i ↦ if i ∈ S then (1 : ℝ) else 0
      !![x 0, x 1, x 0 + x 2; x 1, x 0 + x 2, 2 * x 1; x 2, x 1, x 0 + x 2] :=
  pathThree_columns _

/-- Endpoint target: the columns are `e₀`, `e₁`, `e₀ + e₂`. -/
private lemma pathThree_walks_endpoint :
    (pathGraph 3).subsetWalkMatrix {0} = !![1, 0, 1; 0, 1, 0; 0, 0, 1] := by
  rw [pathThree_walks]
  norm_num

/-- Centre target: the two length-two returns to the centre go via different neighbours. -/
private lemma pathThree_walks_center :
    (pathGraph 3).subsetWalkMatrix {1} = !![0, 1, 0; 1, 0, 2; 0, 1, 0] := by
  rw [pathThree_walks]
  norm_num

/-- All-vertex target: column zero is all ones and column one records degrees. -/
private lemma pathThree_walks_univ :
    (pathGraph 3).subsetWalkMatrix Finset.univ = !![1, 1, 2; 1, 2, 2; 1, 1, 2] := by
  rw [pathThree_walks]
  norm_num

/-- Starting with all ones instead of the endpoint mask fails at vertex `2` for length zero. -/
example : ((pathGraph 3).subsetWalkMatrix {0}).col 0 ≠
    ((pathGraph 3).subsetWalkMatrix Finset.univ).col 0 := by
  intro h
  have h₂ := congrFun h 2
  norm_num [pathThree_walks_endpoint, pathThree_walks_univ, Matrix.col] at h₂

private lemma det_pathThree_walks_endpoint : ((pathGraph 3).subsetWalkMatrix {0}).det = 1 := by
  norm_num [pathThree_walks_endpoint, det_fin_three]

private lemma rank_pathThree_walks_endpoint : ((pathGraph 3).subsetWalkMatrix {0}).rank = 3 := by
  exact rank_of_det_ne_zero (by rw [det_pathThree_walks_endpoint]; norm_num)

/-- If the endpoint rows coincide, the top two rows suffice; a nonsingular leading minor
certifies that both are needed. -/
private lemma rank_eq_two_of_rows (M : Matrix (Fin 3) (Fin 3) ℝ) (hrow : M 0 = M 2)
    (hminor : (M.submatrix (Fin.castSucc : Fin 2 → Fin 3) Fin.castSucc).det ≠ 0) :
    M.rank = 2 := by
  let B := M.submatrix (Fin.castSucc : Fin 2 → Fin 3) id
  have hdup : B.submatrix ![0, 1, 0] id = M := by
    ext i j
    fin_cases i
    · rfl
    · rfl
    · exact congrFun hrow j
  apply le_antisymm
  · rw [← hdup]
    exact (B.rank_submatrix_le _ _).trans B.rank_le_height
  · simpa only [rank_of_det_ne_zero hminor, Fintype.card_fin] using
      M.rank_submatrix_le (Fin.castSucc : Fin 2 → Fin 3) Fin.castSucc

example : ((pathGraph 3).subsetWalkMatrix {1}).det = 0 := by
  norm_num [pathThree_walks_center, det_fin_three]

private lemma rank_pathThree_walks_center : ((pathGraph 3).subsetWalkMatrix {1}).rank = 2 := by
  rw [pathThree_walks_center]
  apply rank_eq_two_of_rows _ rfl
  norm_num [det_fin_two, Matrix.submatrix]

private lemma rank_pathThree_walks_univ :
    ((pathGraph 3).subsetWalkMatrix Finset.univ).rank = 2 := by
  rw [pathThree_walks_univ]
  apply rank_eq_two_of_rows _ rfl
  norm_num [det_fin_two, Matrix.submatrix]

section Recovery

variable (H : SimpleGraph (Fin 3)) [DecidableRel H.Adj] (T : Finset (Fin 3))

example (hw : (pathGraph 3).subsetWalkMatrix {0} = H.subsetWalkMatrix T) :
    pathGraph 3 = H ∧ {0} = T :=
  eq_of_subsetWalkMatrix_eq hw (by rw [rank_pathThree_walks_endpoint]; decide)

example (hw : (pathGraph 3).subsetWalkMatrix {1} = H.subsetWalkMatrix T) :
    pathGraph 3 = H ∧ {1} = T :=
  eq_of_subsetWalkMatrix_eq hw (by rw [rank_pathThree_walks_center])

example (hw : (pathGraph 3).subsetWalkMatrix Finset.univ = H.subsetWalkMatrix T) :
    pathGraph 3 = H ∧ Finset.univ = T :=
  eq_of_subsetWalkMatrix_eq hw (by rw [rank_pathThree_walks_univ])

end Recovery

private lemma triangle_walks_center :
    (⊤ : SimpleGraph (Fin 3)).subsetWalkMatrix {1} = !![0, 1, 1; 1, 0, 2; 0, 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [subsetWalkMatrix, pow_two, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_three,
      adjMatrix_apply]

/-- The triangle adds the edge between the endpoints of the path. -/
example : ¬ (pathGraph 3).Adj 0 2 ∧ (⊤ : SimpleGraph (Fin 3)).Adj 0 2 := by
  norm_num [pathGraph_adj]

private def centerPrefix : Matrix (Fin 3) (Fin 2) ℝ := !![0, 1; 1, 0; 0, 1]

/-- With the centre target, neither of the first two columns detects the new edge. -/
example : ((pathGraph 3).subsetWalkMatrix {1}).submatrix id Fin.castSucc = centerPrefix ∧
    ((⊤ : SimpleGraph (Fin 3)).subsetWalkMatrix {1}).submatrix id Fin.castSucc = centerPrefix := by
  constructor
  · rw [pathThree_walks_center]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [triangle_walks_center]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

/-- The new length-two walk `0 — 2 — 1` distinguishes the graphs in the last column. -/
example : (pathGraph 3).subsetWalkMatrix {1} 0 2 = 0 ∧
    (⊤ : SimpleGraph (Fin 3)).subsetWalkMatrix {1} 0 2 = 1 :=
  ⟨congrFun (congrFun pathThree_walks_center 0) 2, congrFun (congrFun triangle_walks_center 0) 2⟩

/-- Even with all vertices marked, the rank threshold cannot be lowered from `n - 1` to `n - 2`. -/
private lemma not_rigid_at_two :
    ¬ ∀ (G H : SimpleGraph (Fin 4)) [DecidableRel G.Adj] [DecidableRel H.Adj],
      G.subsetWalkMatrix Finset.univ = H.subsetWalkMatrix Finset.univ →
      4 - 2 ≤ (G.subsetWalkMatrix Finset.univ).rank → G = H := by
  intro rigid
  obtain ⟨hne, _, hw, hr⟩ := endpoint_swap_collision
  exact hne (rigid _ _ hw (by rw [hr]))

/-- No walks end in the empty set, regardless of the graph. -/
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : G.subsetWalkMatrix ∅ = 0 := by
  ext i j
  simp [walks_apply_eq_sum_card]

/-- At `n = 0`, both matrix equality and the truncated rank bound are automatic. -/
example (G H : SimpleGraph (Fin 0)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (S T : Finset (Fin 0)) : G = H ∧ S = T :=
  eq_of_subsetWalkMatrix_eq (Subsingleton.elim _ _) (Nat.zero_le _)

end WalkRecovery
