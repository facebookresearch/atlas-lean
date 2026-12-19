/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.GraphProducts.RootedSpectrum
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

open SimpleGraph SimpleGraph.RootedProduct Matrix Polynomial

-- A three-vertex base path with rooted paths of orders one, two and three attached.
private abbrev I := Fin 3
private abbrev W (i : I) := Fin (i.val + 1)
private abbrev H (i : I) := pathGraph (i.val + 1)
private def center (i : I) : W i := ⟨i.val / 2, by omega⟩
private def ends (i : I) : W i := ⟨0, by omega⟩
private abbrev base := pathGraph 3
private abbrev mixed (r : ∀ i, W i) := graph base H r
private noncomputable abbrev χ {J R : Type*} [Fintype J] [DecidableEq J] [CommRing R]
    (G : SimpleGraph J) [DecidableRel G.Adj] := (G.adjMatrix R).charpoly
private abbrev deleted {J : Type*} (G : SimpleGraph J) (r : J) := G.induce ({r}ᶜ : Set J)

private lemma full_local (R : Type*) [CommRing R] :
    χ (R := R) (H 0) = X ∧ χ (R := R) (H 1) = X ^ 2 - 1 ∧ χ (R := R) (H 2) = X ^ 3 - 2 * X := by
  refine ⟨?_, ?_, ?_⟩
  · change ((pathGraph 1).adjMatrix R).charmatrix.det = _
    rw [det_fin_one]; simp [adjMatrix_apply]
  · change ((pathGraph 2).adjMatrix R).charmatrix.det = _
    rw [det_fin_two]
    norm_num [charmatrix_apply, adjMatrix_apply, diagonal_apply, pathGraph_adj]; ring
  · change ((pathGraph 3).adjMatrix R).charmatrix.det = _
    rw [det_fin_three]
    norm_num [charmatrix_apply, adjMatrix_apply, diagonal_apply, pathGraph_adj]; ring

private lemma deleted_det {n : ℕ} (R : Type*) [CommRing R] (r : Fin (n + 1)) :
    χ (R := R) (deleted (pathGraph (n + 1)) r) =
      (((pathGraph (n + 1)).adjMatrix R).charmatrix.submatrix r.succAbove r.succAbove).det := by
  change ((deleted (pathGraph (n + 1)) r).adjMatrix R).charmatrix.det = _
  let lift : Fin n ≃ ↥({r}ᶜ : Set (Fin (n + 1))) := finSuccAboveEquiv r
  rw [← det_submatrix_equiv_self lift]
  congr 1; ext i j : 1; by_cases e : i = j
  · subst j; simp [adjMatrix_apply]
  · have ne := (Fin.succAbove_right_injective (p := r)).ne e
    have ne' := lift.injective.ne e
    simp only [submatrix_apply, charmatrix_apply_ne _ _ _ ne, charmatrix_apply_ne _ _ _ ne']; rfl

private lemma local_data (R : Type*) [CommRing R] (r : ∀ i, W i) :
    χ (R := R) (deleted (H 0) (r 0)) = 1 ∧ χ (R := R) (deleted (H 1) (r 1)) = X := by
  constructor
  · change χ (R := R) (deleted (pathGraph 1) _) = _; rw [deleted_det, det_fin_zero]
  · change χ (R := R) (deleted (pathGraph 2) _) = _; rw [deleted_det, det_fin_one]
    simp [adjMatrix_apply]

private lemma mixed_formula (R : Type*) [CommRing R] (r : ∀ i, W i) :
    χ (R := R) (mixed r) = X ^ 6 - 4 * X ^ 4 + 4 * X ^ 2 -
      X ^ 2 * χ (R := R) (deleted (H 2) (r 2)) := by
  obtain ⟨p0, p1, p2⟩ := full_local R
  obtain ⟨d0, d1⟩ := local_data R r
  change ((graph base H r).adjMatrix R).charpoly = _
  rw [charpoly_eq_condensed base H r, det_fin_three]
  norm_num [condensed, diagonal_apply, adjMatrix_apply, pathGraph_adj, χ] at p0 p1 p2 d0 d1 ⊢
  rw [p0, p1, p2, d0, d1]; ring

-- Moving the last root from the center to an end leaves all full polynomials unchanged
-- but changes the coefficient of X². The same calculation works modulo six.
private lemma last_center (R : Type*) [CommRing R] :
    χ (R := R) (deleted (H 2) (center 2)) = X ^ 2 := by
  change χ (R := R) (deleted (pathGraph 3) (1 : Fin 3)) = _
  rw [deleted_det, det_fin_two]; norm_num [submatrix_apply, charmatrix_apply, diagonal_apply,
    adjMatrix_apply, pathGraph_adj, Fin.succAbove]; ring
private lemma last_end (R : Type*) [CommRing R] :
    χ (R := R) (deleted (H 2) (ends 2)) = X ^ 2 - 1 := by
  change χ (R := R) (deleted (pathGraph 3) (0 : Fin 3)) = _
  rw [deleted_det, det_fin_two]; norm_num [submatrix_apply, charmatrix_apply, diagonal_apply,
    adjMatrix_apply, pathGraph_adj, Fin.succAbove]; ring
example : χ (R := ℤ) (mixed center) = X ^ 6 - 5 * X ^ 4 + 4 * X ^ 2 ∧
    χ (R := ℤ) (mixed ends) = X ^ 6 - 5 * X ^ 4 + 5 * X ^ 2 := by
  constructor <;> rw [mixed_formula] <;> first | rw [last_center]; ring | rw [last_end]; ring
example : χ (R := ZMod 6) (mixed center) = X ^ 6 - 5 * X ^ 4 + 4 * X ^ 2 := by
  rw [mixed_formula, last_center]; ring

-- Godsil–McKay, Fig. 1 (p. 22): the same three-vertex path with a pendant edge at each vertex.
-- Formula (7) gives the quotient substitution; its polynomial value at the pole zero is -1.
-- The negative-reciprocal evaluation here is distinct from their positive-reciprocal (9) for trees.
example : (χ (R := ℚ) (pendant base)).eval 0 = -1 := by rw [eval_pendant]; norm_num
example : (χ (R := ℚ) (pendant base)).eval 2 = 3 := by
  rw [eval_pendant]; have eq := (full_local ℚ).2.2
  change (base.adjMatrix ℚ).charpoly = _ at eq
  rw [ite_eq_right (by decide : (2 : ℚ) ≠ 0), eq]; norm_num
example : (χ (R := ℚ) (pendant base)).eval (-(2 : ℚ)⁻¹) = -(3 / 64) := by
  have h := pendant_reciprocity base (by decide : (2 : ℚ) ≠ 0)
  have eq := (full_local ℚ).2.2; change (base.adjMatrix ℚ).charpoly = _ at eq
  conv_rhs at h => rw [eval_pendant, ite_eq_right (by decide : (2 : ℚ) ≠ 0), eq]
  norm_num at h ⊢; linarith
