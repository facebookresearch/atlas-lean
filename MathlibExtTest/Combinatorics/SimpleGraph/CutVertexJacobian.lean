/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.CutVertexJacobian
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fin.VecNotation

open SimpleGraph SimpleGraph.CutVertex Matrix
open MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted

private abbrev T : SimpleGraph (Option (Fin 2)) := ⊤
private abbrev K := join T T
private lemma conn : T.Connected := connected_top
private def a : Fin 2 → ℤ := ![1, 0]
private def f : Fin 2 → ℤ := ![2, 1]
private abbrev left : Fin 2 ⊕ Fin 2 → ℤ := Sum.elim a 0
private abbrev right : Fin 2 ⊕ Fin 2 → ℤ := Sum.elim 0 a

private lemma matrix : ground T = !![2, -1; -1, 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
private lemma three : numSpanningTrees T = 3 := by
  have e := kirchhoff_matrix_tree_of_root T none
  have eq : (reducedLaplacian T none).det = 3 := by
    let idx : Fin 2 ≃ {v : Option (Fin 2) // v ≠ none} :=
      ⟨fun i => ⟨some i, by simp⟩, fun v => v.val.get (Option.isSome_iff_ne_none.mpr v.prop),
       fun _ => rfl, by
         rintro ⟨(_ | i), h⟩
         · exact (h rfl).elim
         · rfl⟩
    rw [← det_submatrix_equiv_self idx]; change (ground T).det = 3
    rw [matrix]; norm_num [det_fin_two]
  exact_mod_cast e.symm.trans eq

-- Two triangles sharing a vertex have nine classes, but no element of order nine.
example : Nat.card (Classes K) = 9 := by
  rw [class_count _ (join_connected _ _ conn conn), tree_product, three]
example (u : Classes K) : (3 : ℤ) • u = 0 := by
  have kill (b : Classes T) : (3 : ℤ) • b = 0 := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ b
    change (3 : ℤ) • (Submodule.Quotient.mk x : Classes T) = 0
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    use (ground T).cramer x
    have h := mulVec_cramer (ground T) x
    rw [show (ground T).det = 3 by rw [matrix]; norm_num [det_fin_two]] at h
    exact h
  apply (decompose T T).injective; rw [map_smul, map_zero]; exact Prod.ext (kill _) (kill _)

-- The potential (2,1) produces three times the divisor (1,0). Its square is 2/3 mod 1.
private lemma selfValue : pairing T conn (Submodule.Quotient.mk a) (Submodule.Quotient.mk a) =
    ((2 / 3 : ℚ) : AddCircle (1 : ℚ)) := by
  rw [pairing_fire _ conn a a f (m := 3) (by decide) (by
    rw [matrix]; ext i; fin_cases i <;> decide +kernel)]
  congr 1
example : pairing K (join_connected _ _ conn conn) (Submodule.Quotient.mk left)
    (Submodule.Quotient.mk right) = 0 := by
  rw [orthogonal T T conn conn, decompose_mk, decompose_mk]
  change pairing T conn (Submodule.Quotient.mk a) 0 + pairing T conn 0 (Submodule.Quotient.mk a) = 0
  simp
example : pairing K (join_connected _ _ conn conn) (Submodule.Quotient.mk left)
    (Submodule.Quotient.mk left) = ((2 / 3 : ℚ) : AddCircle (1 : ℚ)) := by
  rw [orthogonal T T conn conn, decompose_mk]; change pairing T conn _ _ + pairing T conn 0 0 = _
  simp [selfValue]

-- Integral divisibility, not equality of total chip numbers, detects a nonprincipal class.
example : (Submodule.Quotient.mk a : Classes T) ≠ 0 := by
  intro h; change (Submodule.Quotient.mk a : Classes T) = Submodule.Quotient.mk 0 at h
  have bad := (class_eq_iff T conn a 0).mp h 0
  rw [matrix, det_fin_two, adjugate_fin_two] at bad
  norm_num [mulVec, dotProduct, Fin.sum_univ_two, a] at bad
