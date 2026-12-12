/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.AutonneTakagi
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped Matrix
open Matrix Polynomial

namespace MathlibExtTest.LinearAlgebra.Matrix.AutonneTakagi

-- The scalar expansion uses products of entries in the *same* unitary column, not conjugates.
example {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hs : A.IsSymm) :
    ∃ U : unitaryGroup (Fin n) ℂ, ∀ i j,
      A i j = ∑ k : Fin n, A.toEuclideanLin.singularValues k • (U.val i k * U.val j k) := by
  obtain ⟨U, hU⟩ := A.exists_autonne_takagi hs
  refine ⟨U, fun i j => ?_⟩
  have h := congrArg (fun B : Matrix (Fin n) (Fin n) ℂ => B i j) hU
  rw [Matrix.mul_apply] at h
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply] at h
  refine h.trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [Complex.real_smul]; ring

private abbrev A : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![0, Complex.I, -Complex.I]
private abbrev b : Fin 3 → ℝ := ![1, 1, 0]

-- A non-Hermitian, singular example: the zero occurs first in the input, but the canonical
-- diagonal is (1,1,0). Both occurrences of the positive singular value must survive.
example : ∃ U : unitaryGroup (Fin 3) ℂ, A = U.val * diagonal (fun i => (b i : ℂ)) * U.valᵀ := by
  let T := A.toEuclideanLin
  let G := T.adjoint ∘ₗ T
  have he : G = (star A * A).toEuclideanLin := by
    dsimp [G, T]; rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    exact (Matrix.toLpLin_mul_same 2 (star A) A).symm
  have hg : star A * A = diagonal ![(0 : ℂ), 1, 1] := by
    rw [show star A = diagonal (fun i => star (![0, Complex.I, -Complex.I] i)) by
      simp [A, star_eq_conjTranspose, diagonal_conjTranspose]]
    rw [show A = diagonal _ from rfl, diagonal_mul_diagonal]
    congr 1; funext i; fin_cases i <;> norm_num
  have hroots : G.charpoly.roots = ([0, 1, 1] : List ℂ) := by
    rw [he, hg, toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin, charpoly_diagonal,
      Polynomial.roots_prod _ _ (by simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])]
    simp [Fin.univ_val_map, List.ofFn_succ]
  have hvals := T.isSymmetric_adjoint_comp_self.roots_charpoly_eq_eigenvalues
    (n := 3) finrank_euclideanSpace_fin
  have heq := congrArg (Multiset.map Complex.re) (hvals.symm.trans hroots)
  simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
    List.map_cons, Complex.zero_re, Complex.one_re, List.map_nil] at heq
  have hv : T.isSymmetric_adjoint_comp_self.eigenvalues finrank_euclideanSpace_fin = b := by
    apply List.ofFn_inj.mp
    have hsorted := T.isSymmetric_adjoint_comp_self.eigenvalues_antitone finrank_euclideanSpace_fin
    apply List.Perm.eq_of_sortedGE hsorted.sortedGE_ofFn
    · norm_num [b, List.ofFn_succ, List.sortedGE_iff_pairwise]
    · refine (Multiset.coe_eq_coe.mp heq).trans ?_
      simp [b, List.ofFn_succ]
      exact List.perm_append_comm (l₁ := [0]) (l₂ := [1, 1])
  obtain ⟨U, hU⟩ := A.exists_autonne_takagi (diagonal_transpose _)
  have hσ (i : Fin 3) : T.singularValues i = b i := by
    rw [T.singularValues_fin finrank_euclideanSpace_fin, hv]; fin_cases i <;> simp [b]
  refine ⟨U, ?_⟩
  simpa only [← hσ] using hU

end MathlibExtTest.LinearAlgebra.Matrix.AutonneTakagi
