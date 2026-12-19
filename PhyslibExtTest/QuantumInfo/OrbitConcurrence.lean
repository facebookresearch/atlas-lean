/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.OrbitConcurrence

noncomputable section
open Matrix PhyslibExt.QuantumInfo.OrbitConcurrence
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder Kronecker
namespace PhyslibExtTest.QuantumInfo.OrbitConcurrence

/-- Computational ordering: 00, 01, 10, 11. -/
private abbrev e := (finProdFinEquiv (m := 2) (n := 2)).symm
/-- Turn an arbitrary normalized probability vector into a physical diagonal two-qubit state. -/
private def classicalState (p : ProbDistribution (Fin 4)) : MState (Qubit × Qubit) :=
  (MState.ofClassical p).relabel e.symm
private lemma diag_state (p : ProbDistribution (Fin 4)) :
    ((classicalState p).relabel e).m = diagonal (fun i ↦ ((p i : ℝ) : ℂ)) := by
  simp only [classicalState, MState.relabel_relabel, Equiv.self_trans_symm, MState.relabel_refl]
  rfl
/-- Supply this state's real spectrum rather than assume an abstract list of eigenvalues. -/
private lemma sample (l : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ l i) (hs : ∑ i, l i = 1) (ha : Antitone l) :
    let ρ := classicalState (ProbDistribution.mk' l hp hs)
    IsGreatest (Set.range fun u : unitaryGroup (Qubit × Qubit) ℂ ↦ woottersFormula (ρ.uConj u))
      (max 0 (l 0 - l 2 - 2 * Real.sqrt (l 1 * l 3))) := by
  intro ρ; obtain ⟨u, _, h, optimal⟩ := attaining_unitary_of_eigenbasis ρ 1 l ha (by
    change ((classicalState _).relabel e).m = _; rw [diag_state]; simp; intro i; rfl)
  rwa [h] at optimal

-- In this full-rank case the two repeated singular values at the optimum are 1/8, larger
-- than the third state eigenvalue 3/32. One cannot assume their relative order.
example : ∃ ρ : MState (Qubit × Qubit), (ρ.relabel e).m = diagonal (fun i ↦
    ((![19 / 32, 1 / 4, 3 / 32, 1 / 16] i : ℝ) : ℂ)) ∧ IsGreatest (Set.range fun u : unitaryGroup
      (Qubit × Qubit) ℂ ↦ woottersFormula (ρ.uConj u)) (1 / 4) := by
  let l : Fin 4 → ℝ := ![19 / 32, 1 / 4, 3 / 32, 1 / 16]
  have hp (i) : 0 ≤ l i := by fin_cases i <;> norm_num [l]
  have hs : ∑ i, l i = 1 := by norm_num [l, Fin.sum_univ_four]
  have ha : Antitone l := by intro i j h; fin_cases i <;> fin_cases j <;> norm_num [l] at *
  refine ⟨classicalState (ProbDistribution.mk' l hp hs), diag_state _, ?_⟩
  have h := sample l hp hs ha
  have r : Real.sqrt (1 / 4 * (1 / 16) : ℝ) = 1 / 8 := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have value : max 0 (l 0 - l 2 - 2 * Real.sqrt (l 1 * l 3)) = (1 / 4 : ℝ) := by
    change max 0 (19 / 32 - 3 / 32 - 2 * Real.sqrt (1 / 4 * (1 / 16) : ℝ)) = _; rw [r]; norm_num
  change IsGreatest _ _ at h; rwa [value] at h

-- A rank-two diagonal state has maximum 3/4, with no inverse needed on its kernel.
example : ∃ ρ : MState (Qubit × Qubit), IsGreatest (Set.range fun u : unitaryGroup
    (Qubit × Qubit) ℂ ↦ woottersFormula (ρ.uConj u)) (3 / 4) := by
  let l : Fin 4 → ℝ := ![3 / 4, 1 / 4, 0, 0]
  have hp (i) : 0 ≤ l i := by fin_cases i <;> norm_num [l]
  have hs : ∑ i, l i = 1 := by norm_num [l, Fin.sum_univ_four]
  have ha : Antitone l := by intro i j h; fin_cases i <;> fin_cases j <;> norm_num [l] at *
  refine ⟨classicalState (ProbDistribution.mk' l hp hs), ?_⟩
  convert sample l hp hs ha using 1; norm_num [l]

-- A product of a genuinely complex qubit with itself has zero Wootters formula. Omitting
-- the transpose of the positive square root would instead give a nonzero spin expectation.
private def v : Ket (Fin 4) where
  vec := ![1 / 2, Complex.I / 2, Complex.I / 2, -(1 / 2)]
  normalized' := by norm_num [Fin.sum_univ_four, norm_div]
example : woottersFormula ((MState.pure v).relabel e.symm) = 0 := by
  let σ := MState.pure v
  have root : σ.M.sqrt.mat = σ.m := by
    exact (CFC.sqrt_unique (HermitianMat.sqrt_sq σ.nonneg)
      (HermitianMat.zero_le_iff.mp σ.M.sqrt_nonneg).nonneg).symm.trans
      (CFC.sqrt_unique (MState.pure_mul_self v) σ.psd.nonneg)
  let S := (Qubit.Y.val ⊗ₖ Qubit.Y.val).submatrix e e
  have s : S=!![0, 0, 0, -1; 0, 0, 1, 0; 0, 1, 0, 0; -1, 0, 0, 0] := by
    have a : e 0 = (0, 0) := by decide
    have b : e 1 = (0, 1) := by decide
    have c : e 2 = (1, 0) := by decide
    have d : e 3 = (1, 1) := by decide
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [S, Matrix.submatrix_apply, a, b, c, d, Qubit.Y,
      kroneckerMap_apply, Complex.I_sq]
  have P : σ.m = vecMulVec v.vec (star v.vec) := by ext i j; rfl
  have g : σ.mᵀ * S * σ.m = 0 := by
    rw [P, transpose_vecMulVec, vecMulVec_mul, vecMulVec_mul_vecMulVec]
    have z : (v.vec ᵥ* S) ⬝ᵥ v.vec = 0 := by
      rw [s]; change (∑ j : Fin 4, _ * v.vec j) = 0
      rw [Fin.sum_univ_four]
      norm_num [v, Matrix.vecMul, dotProduct, Fin.sum_univ_four, Complex.I_sq]
      ring_nf; norm_num [Complex.I_sq]
    rw [z, zero_smul, vecMulVec_zero]
  unfold woottersFormula; change max 0 (2 * ‖(((σ.relabel e.symm).relabel e).M.sqrt.mat)ᵀ * S*
    ((σ.relabel e.symm).relabel e).M.sqrt.mat‖ -
    ((((σ.relabel e.symm).relabel e).M.sqrt.mat)ᵀ * S *
       ((σ.relabel e.symm).relabel e).M.sqrt.mat).traceNorm) = 0
  simp only [MState.relabel_relabel, Equiv.self_trans_symm, MState.relabel_refl, root, g, norm_zero,
    Matrix.traceNorm_zero]; norm_num

end PhyslibExtTest.QuantumInfo.OrbitConcurrence
