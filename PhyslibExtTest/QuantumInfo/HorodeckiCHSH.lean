/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.HorodeckiCHSH
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix TwoQubit Complex Polynomial
open scoped Kronecker
noncomputable section
namespace HorodeckiExamples

private abbrev Q := Fin 2
private noncomputable def ket : Ket (Q × Q) where
  vec p := if p = (0, 0) then 3/5 else if p = (1, 1) then 4/5 else 0
  normalized' := by norm_num [Fintype.sum_prod_type, Fin.sum_univ_two]
private abbrev ρ := MState.pure ket
private abbrev s : ℝ := 24/25
private def diagT : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![s, -s, 1]

private lemma corr_eq : pauliCorrelations ρ = diagT := by
  apply Matrix.ext; intro i j
  change inner ℝ ρ.M _ = _
  rw [HermitianMat.inner_eq_re_trace]
  change (ρ.m * (PauliMatrix.pauliMatrix (.inr i) ⊗ₖ PauliMatrix.pauliMatrix (.inr j))).trace.re = _
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, ρ,
      MState.pure_apply, ket, Ket.apply, Matrix.kronecker_apply, PauliMatrix.pauliMatrix,
      diagT, diagonal_apply, map_ofNat]

private lemma sorted_pair : topTwoCorrelationSum ρ = 1 + s^2 := by
  let T := pauliCorrelations ρ
  let A := Tᵀ * T
  have hA : A.IsHermitian := by
    change (Tᵀ*T).IsHermitian; rw [← conjTranspose_eq_transpose_of_trivial]
    exact isHermitian_conjTranspose_mul_self _
  let e := (isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues finrank_euclideanSpace_fin
  change e 0 + e 1 = _
  let vals : Fin 3 → ℝ := ![s^2,s^2,1]
  have hD : A = Matrix.diagonal vals := by
    simp only [A,T,corr_eq,diagT,diagonal_transpose,diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal; funext i; fin_cases i <;> norm_num [vals]
  have hc : A.toEuclideanLin.charpoly = ∏ i : Fin 3, (X-C (vals i)) := by
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_eq_toLin, Matrix.charpoly_toLin, hD,
      charpoly_diagonal]
  have hr : A.toEuclideanLin.charpoly.roots = ([1,s^2,s^2] : List ℝ) := by
    rw [hc, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ X_sub_C_ne_zero _))]
    simp [vals]
    exact (List.Perm.cons _ (List.Perm.swap ..)).trans (List.Perm.swap ..)
  have hs := (isSymmetric_toEuclideanLin_iff.mpr hA).sort_roots_charpoly_eq_eigenvalues
    finrank_euclideanSpace_fin
  change _ = List.ofFn e at hs
  rw [hr] at hs
  have sorted : List.ofFn e = [1,s^2,s^2] := by
    rw [← hs]
    change [1,s^2,s^2].mergeSort (fun x y : ℝ ↦ decide (x ≥ y)) = _
    apply List.mergeSort_of_pairwise
    norm_num [List.pairwise_cons]
  have h0 := congrArg (fun l : List ℝ ↦ l[0]!) sorted
  have h1 := congrArg (fun l : List ℝ ↦ l[1]!) sorted
  simp at h0 h1; linarith

-- The Gram eigenvalues are 1, (24/25)², (24/25)², so summing the two smaller values
-- would give the wrong maximum. The optimum is attained and exceeds the classical bound.
example :
    IsGreatest {z : ℝ | ∃ a c b d : EuclideanSpace ℝ (Fin 3),
      ‖a‖ = 1 ∧ ‖c‖ = 1 ∧ ‖b‖ = 1 ∧ ‖d‖ = 1 ∧ z = |spinCHSH ρ a c b d|}
      (2 * √(1 + (24/25 : ℝ)^2)) ∧
    ∃ a c b d : EuclideanSpace ℝ (Fin 3),
      ‖a‖ = 1 ∧ ‖c‖ = 1 ∧ ‖b‖ = 1 ∧ ‖d‖ = 1 ∧ 2 < |spinCHSH ρ a c b d| := by
  refine ⟨sorted_pair ▸ horodecki_chsh_max ρ, (chsh_violation_iff ρ).2 ?_⟩
  rw [sorted_pair]; norm_num

-- At zero correlation the spin optimum is zero, not the value two attainable by the
-- constant (non-spin) observables. No normalization of a zero image is needed.
example : topTwoCorrelationSum (MState.uniform : MState (Q × Q)) = 0 := by
  let τ : MState (Q × Q) := MState.uniform
  have hz : pauliCorrelations τ = 0 := by
    apply Matrix.ext; intro i j
    change inner ℝ τ.M _ = _
    rw [HermitianMat.inner_eq_re_trace]
    change (τ.m *
      (PauliMatrix.pauliMatrix (.inr i) ⊗ₖ PauliMatrix.pauliMatrix (.inr j))).trace.re = _
    fin_cases i <;> fin_cases j <;>
      norm_num [τ, MState.uniform, MState.ofClassical, MState.m, HermitianMat.diagonal,
        Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, diagonal_apply,
        Matrix.kronecker_apply, PauliMatrix.pauliMatrix]
  let T := pauliCorrelations τ
  let A := Tᵀ * T
  have hA : A.IsHermitian := by
    change (Tᵀ * T).IsHermitian; rw [← conjTranspose_eq_transpose_of_trivial]
    exact isHermitian_conjTranspose_mul_self _
  let h := isSymmetric_toEuclideanLin_iff.mpr hA
  have hzero : A.toEuclideanLin = 0 := by simp [A,T,hz]
  have spec0 (i : Fin 3) : h.eigenvalues finrank_euclideanSpace_fin i = 0 := by
    obtain ⟨he, hn⟩ := h.hasEigenvector_eigenvectorBasis finrank_euclideanSpace_fin i
    have hap (x : EuclideanSpace ℝ (Fin 3)) : A.toEuclideanLin x = 0 := by rw [hzero]; rfl
    rw [Module.End.mem_eigenspace_iff, hap] at he
    exact (smul_eq_zero.mp he.symm).resolve_right hn
  change h.eigenvalues finrank_euclideanSpace_fin 0 +
    h.eigenvalues finrank_euclideanSpace_fin 1 = 0
  rw [spec0,spec0,add_zero]

end HorodeckiExamples
