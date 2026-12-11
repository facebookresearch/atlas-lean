/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.TreeDistanceLaplacian
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open SimpleGraph Matrix Finset

private abbrev star₅ := starGraph (0 : Fin 5)
private abbrev path₅ := pathGraph 5
private lemma star_tree : star₅.IsTree := isTree_starGraph _
private lemma path_tree : path₅.IsTree := isTree_pathGraph_add_one 4

-- Same determinant despite the different degree sequences. The distance inverses
-- distinguish them: entry (0,1) is 1/4 for the star and 1/2 for the path.
example : (star₅.graphDistanceMatrix ℤ).det = 32 ∧ (path₅.graphDistanceMatrix ℤ).det = 32 ∧
    (star₅.graphDistanceMatrix ℝ)⁻¹ 0 1 = 1/4 ∧ (path₅.graphDistanceMatrix ℝ)⁻¹ 0 1 = 1/2 := by
  have es : star₅.edgeFinset.card = 4 := by decide +kernel
  have ep : path₅.edgeFinset.card = 4 := by decide +kernel
  refine ⟨by rw [star_tree.graphDistanceMatrix_det, es]; norm_num,
    by rw [path_tree.graphDistanceMatrix_det, ep]; norm_num, ?_, ?_⟩
  · rw [(star_tree.graphDistanceMatrix_inverse star₅).2, es]
    norm_num [lapMatrix, degMatrix, adjMatrix_apply, vecMulVec, starGraph_adj, star₅,
      show star₅.degree 0 = 4 by decide +kernel,
      degree_starGraph_of_ne_center (by decide : (1 : Fin 5) ≠ 0)]
  · rw [(path_tree.graphDistanceMatrix_inverse path₅).2, ep]
    have h : path₅.degree 1 = 2 := by decide +kernel
    norm_num [lapMatrix, degMatrix, adjMatrix_apply, vecMulVec, h,
      show path₅.Adj 0 1 by decide +kernel]

-- The strictly concave quadratic form is optimized by signed weights, not by
-- a probability on the vertices. The star's center has weight -1.
private noncomputable def mass (i : Fin 5) : ℝ := if i = 0 then -1 else 1/2
example : mass 0 = -1 ∧ ∑ i, mass i = 1 ∧
    mass ⬝ᵥ (star₅.graphDistanceMatrix ℝ *ᵥ mass) = 2 := by
  have sum : ∑ i, mass i = 1 := by norm_num [mass, Fin.sum_univ_succ]
  have eq := (star_tree.graphDistanceMatrix_mass_one star₅ mass sum).2.mpr (by
    intro i; by_cases h : i = 0
    · subst i; norm_num [mass, show star₅.degree 0 = 4 by decide +kernel]
    · norm_num [mass, star₅, h, degree_starGraph_of_ne_center h])
  rw [show star₅.edgeFinset.card = 4 by decide +kernel] at eq
  norm_num at eq; exact ⟨by simp [mass], sum, eq⟩

-- Each column may be translated by its own amount. This nonsymmetric solution
-- on the two-vertex path is not its distance matrix, which has zero diagonal.
example : let X : Matrix (Fin 2) (Fin 2) ℝ := !![3,0;4,-1]
    (pathGraph 2).lapMatrix ℝ * X + (2 : ℝ) • 1 =
      vecMulVec (fun v => (2 : ℝ) - (pathGraph 2).degree v) 1 ∧
    X ≠ (pathGraph 2).graphDistanceMatrix ℝ := by
  dsimp only
  have deg : ∀ v, (pathGraph 2).degree v = 1 := by decide +kernel
  constructor
  · ext i j; change ((pathGraph 2).lapMatrix ℝ * (!![3,0;4,-1] : Matrix (Fin 2) (Fin 2) ℝ)) i j +
        2 * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j = (2 - (pathGraph 2).degree i) * 1
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      norm_num [mul_apply, Fin.sum_univ_two, lapMatrix, degMatrix, adjMatrix_apply, pathGraph_adj,
        vecMulVec, deg, Matrix.one_apply]
  · intro eq; have h := congrFun (congrFun eq 0) 0; norm_num [graphDistanceMatrix] at h

-- Edge count alone would accept a triangle plus an isolate. The matrix identity
-- rejects it, without requiring the candidate solution to be symmetric or hollow.
private abbrev triangleIso := fromRel (fun i j : Fin 4 => i < 3 ∧ j < 3)
example : triangleIso.edgeFinset.card = 3 ∧ ¬∃ X : Matrix (Fin 4) (Fin 4) ℝ,
    triangleIso.lapMatrix ℝ * X + (2 : ℝ) • 1 =
      vecMulVec (fun v => (2 : ℝ) - triangleIso.degree v) 1 := by
  refine ⟨by decide +kernel, ?_⟩
  rintro ⟨X, h⟩; have tree := (triangleIso.lapMatrix_distance_solutions X).mp h |>.1
  have pos := (tree.connected 3 0).degree_pos_left (by decide : (3 : Fin 4) ≠ 0)
  exact (by decide +kernel : ¬0 < triangleIso.degree 3) pos
