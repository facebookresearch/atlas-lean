/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.ConcurrenceOfAssistance

open Matrix PhyslibExt.QuantumInfo.AssistedConcurrence
open scoped Matrix MatrixOrder ComplexOrder Kronecker

namespace PhyslibExtTest.QuantumInfo.ConcurrenceOfAssistance

/-- Two-qubit computational indices. -/
private abbrev B := Qubit × Qubit
/-- Amplitudes for the diagonal square root, before and after spin flip. -/
private noncomputable def v (t : Bool) (i : B) : ℝ :=
  if i = (0, 0) then (if t then 4 / 5 else 3 / 5) else
    if i = (1, 1) then (if t then 3 / 5 else 4 / 5) else 0

/-- A rank-two classical state supported on $|00\rangle$ and $|11\rangle$. -/
private noncomputable def rho (t : Bool) : MState B :=
  MState.ofClassical (.mk' (fun i ↦ (v t i) ^ 2) (fun i ↦ sq_nonneg _) (by
    cases t <;> norm_num [v, Fintype.sum_prod_type, Fin.sum_univ_two]))

private lemma mat (t : Bool) : (rho t).m = diagonal (fun i ↦ (((v t i) ^ 2 : ℝ) : ℂ)) := rfl

private lemma flip : spinFlip (rho false) = rho true := by
  apply MState.ext_m; rw [spinFlip_matrix, mat, mat]; ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Qubit.Y,
      Matrix.kroneckerMap_apply, diagonal_apply, Matrix.map_apply, v, Complex.I_sq]

private lemma root (t : Bool) : (rho t).M.sqrt.mat = diagonal (fun i ↦ (v t i : ℂ)) := by
  let D := diagonal (fun i ↦ (v t i : ℂ))
  have pos : D.PosSemidef := PosSemidef.diagonal (fun i ↦ by
    change (0 : ℂ) ≤ (v t i : ℂ)
    exact_mod_cast (show 0 ≤ v t i by unfold v; split_ifs <;> norm_num))
  have sq : D * D = (rho t).m := by rw [mat, diagonal_mul_diagonal]; congr 1; funext i; simp [sq]
  exact (CFC.sqrt_unique (HermitianMat.sqrt_sq (rho t).nonneg)
    (HermitianMat.zero_le_iff.mp (rho t).M.sqrt_nonneg).nonneg).symm.trans
    (CFC.sqrt_unique sq pos.nonneg)

-- A singular, classically correlated state has assisted concurrence 24/25 (not its square).
-- Its weights are 9/25 and 16/25. The square roots of the spin-flipped weights are interchanged.
example : IsGreatest (attainable (rho false)) (24 / 25) := by
  have h := isGreatest_average (rho false); rw [flip, MState.fidelity_eq_traceNorm_sqrt_mul_sqrt,
    root, root, diagonal_mul_diagonal] at h
  let D := diagonal (fun i ↦ (v true i : ℂ) * (v false i : ℂ))
  have pos : D.PosSemidef := PosSemidef.diagonal (fun ⟨a, b⟩ ↦ by
    fin_cases a <;> fin_cases b <;> norm_num [v, Complex.nonneg_iff])
  change IsGreatest _ D.traceNorm at h
  have tr := congrArg Complex.re pos.traceNorm_eq_trace
  change D.traceNorm = D.trace.re at tr
  have value : D.trace.re = 24 / 25 := by
    norm_num [D, Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two, v]
  rwa [tr, value] at h

/-- A normalized entangled ket with a nonreal relative phase. -/
private noncomputable def ket : Ket B where
  vec i := if i = (0, 0) then 3 / 5 else if i = (1, 1) then 4 * Complex.I / 5 else 0
  normalized' := by norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, norm_div, norm_mul]

example : pureConcurrence ket = 24 / 25 ∧
    (spinFlip (MState.pure ket)).m (0, 0) (1, 1) = -12 * Complex.I / 25 := by
  constructor
  · norm_num [pureConcurrence, ket, Ket.apply, norm_mul, norm_div]
  · rw [spinFlip_matrix]; norm_num [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Qubit.Y, Matrix.kroneckerMap_apply, Matrix.map_apply, MState.pure_apply, ket, Ket.apply,
      map_ofNat]; ring

end PhyslibExtTest.QuantumInfo.ConcurrenceOfAssistance
