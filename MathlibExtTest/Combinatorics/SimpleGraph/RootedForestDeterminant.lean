/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.RootedForestDeterminant
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open SimpleGraph Finset Matrix Polynomial

private abbrev path := fromRel (fun i j : Fin 3 => i.val + 1 = j.val)
private abbrev ends : Finset (Fin 3) := {0,2}

-- The center can be attached to either endpoint: two forests with roots exactly
-- the endpoints. This minor uses the degree in the original path, not in the
-- edgeless induced graph on the single surviving vertex.
example : path.rootedForestCount ends = 2 := by
  have h := path.lapMatrix_det_delete_roots ends
  let s := (endsᶜ : Finset (Fin 3))
  let e := (s.orderIsoOfFin (by decide +kernel : s.card = 1)).toEquiv
  rw [← det_submatrix_equiv_self e, det_fin_one] at h
  have val : ((e 0 : s) : Fin 3) = 1 :=
    (by decide +kernel : ∀ x : Fin 3, x ∈ endsᶜ → x = 1) _ (e 0).prop
  change path.lapMatrix ℤ (e 0).val (e 0).val = _ at h
  rw [val, show path.lapMatrix ℤ 1 1 = 2 by decide +kernel] at h; exact_mod_cast h.symm

private lemma path_matrix (R : Type*) [CommRing R] : path.lapMatrix R =
    !![1,-1,0; -1,2,-1; 0,-1,1] := by
  have deg : ∀ i : Fin 3, path.degree i = if i = 1 then 2 else 1 := by decide +kernel
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [lapMatrix, degMatrix, diagonal_apply, adjMatrix_apply, fromRel_adj, deg]

-- The polynomial is X(X+1)(X+3): three one-root, four two-root, and one
-- three-root forest. Evaluation at 1 gives eight rooted forests in total.
example : (∑ S : Finset (Fin 3), (path.rootedForestCount S : ℤ)) = 8 ∧
    (∑ S ∈ (univ : Finset (Fin 3)).powersetCard 2, (path.rootedForestCount S : ℤ)) = 4 := by
  constructor
  · rw [← det_one_add_lapMatrix_rootedForests, path_matrix, det_fin_three]
    norm_num [Matrix.one_apply]
  · have h := path.matrixForest_coeff 2
    have p : (path.lapMatrix ℤ[X] + diagonal (fun _ => X)).det = X^3 + C 4*X^2 + C 3*X := by
      rw [path_matrix, det_fin_three]; norm_num [diagonal_apply]; ring
    rw [p] at h; simpa [Polynomial.coeff_X] using h.symm

-- Joint inclusion is not equality of root sets: three of the eight forests
-- have both endpoints as roots. The inverse gives the principal minor 3/8.
example : (∑ R ∈ (univ.filter fun R : Finset (Fin 3) => ends ⊆ R), (path.rootedForestCount R : ℚ)) /
    (∑ R : Finset (Fin 3), (path.rootedForestCount R : ℚ)) = 3/8 := by
  rw [matrixForest_root_inclusion]
  let M := path.lapMatrix ℚ + 1
  let K : Matrix (Fin 3) (Fin 3) ℚ := !![5/8,1/4,1/8; 1/4,1/2,1/4; 1/8,1/4,5/8]
  have left : K*M = 1 := by
    dsimp only [M,K]; rw [path_matrix]; decide +kernel
  have inv : M⁻¹ = K := by
    rw [← mul_nonsing_inv_cancel_right M K (isUnit_det_of_left_inverse left), left, one_mul]
  let f (i : Fin 2) : ends := ⟨if i = 0 then 0 else 2, by split_ifs <;> decide⟩
  let e := Equiv.ofBijective f (by
    dsimp [Function.Bijective, Function.Surjective, Function.Injective, f]
    decide +kernel)
  change (M⁻¹.submatrix (Subtype.val : ends → Fin 3) Subtype.val).det = _
  rw [inv, ← det_submatrix_equiv_self e, det_fin_two]
  have a : (e 0).val = 0 := rfl
  have b : (e 1).val = 2 := rfl
  simp only [submatrix_apply, a, b]; norm_num [K]

-- A disconnected edge and isolate. The isolate is a compulsory root in every
-- forest. In Z/6 the diagonal weights (1,1,2) yield 2(1+1+1)=0 even though
-- no weight is zero; the identity does not divide by any root weight.
private abbrev edgeIso := fromRel (fun i j : Fin 3 => i = 0 ∧ j = 1)
example : ∑ S : Finset (Fin 3), (edgeIso.rootedForestCount S : ZMod 6) *
    ∏ i ∈ S, (if i = 2 then 2 else 1 : ZMod 6) = 0 := by
  rw [← matrixForest_det, det_fin_three]; decide +kernel

-- With no vertices the count and the determinant are one, not zero.
example : (⊥ : SimpleGraph (Fin 0)).rootedForestCount ∅ = 1 := by
  have h := (⊥ : SimpleGraph (Fin 0)).lapMatrix_det_delete_roots ∅
  simpa using h.symm

-- At root activities (2,1,3), requiring both endpoints has weight 18 out of 29.
-- The principal minor keeps the center's original path degree of two.
example : let z := ![(2 : ℚ), 1, 3]
    (∑ U ∈ (univ.filter fun U : Finset (Fin 3) => ends ⊆ U),
      (path.rootedForestCount U : ℚ) * ∏ v ∈ U, z v) /
        (∑ U : Finset (Fin 3), (path.rootedForestCount U : ℚ) * ∏ v ∈ U, z v) = 18 / 29 := by
  dsimp only; rw [← matrixForest_required_roots, ← matrixForest_det, path_matrix]
  let e := (endsᶜ.orderIsoOfFin (by decide +kernel : endsᶜ.card = 1)).toEquiv
  have one : (e 0).val = 1 := (by decide : ∀ x : Fin 3, x ∈ endsᶜ → x = 1) _ (e 0).prop
  rw [← det_submatrix_equiv_self e, det_fin_one, det_fin_three]; simp only [submatrix_apply, one]
  norm_num [ends, diagonal_apply]
