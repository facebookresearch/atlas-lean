/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.SteeringEllipsoid

open Matrix PhyslibExt.QuantumInfo.SteeringEllipsoid
open scoped Matrix MatrixOrder Kronecker ComplexOrder

noncomputable section

namespace PhyslibExtTest.QuantumInfo.SteeringEllipsoid

private abbrev V := Fin 3 → ℝ
private abbrev M := Matrix (Fin 3) (Fin 3) ℝ
/-- A biased classical distribution on the two qubits, with no weight on 11. -/
private def weights (i : Qubit × Qubit) : ℝ := !![1 / 2, 1 / 4;1 / 4, 0] i.1 i.2

private noncomputable def state : MState (Qubit × Qubit) where
  M := HermitianMat.diagonal ℂ weights
  nonneg := by
    rw [HermitianMat.zero_le_iff]; apply posSemidef_diagonal_iff.mpr
    rintro ⟨i, j⟩; change 0 ≤ (weights (i, j) : ℂ)
    apply Complex.zero_le_real.mpr; fin_cases i <;> fin_cases j <;> norm_num [weights]
  tr := by norm_num [HermitianMat.trace_diagonal, Fintype.sum_prod_type, Fin.sum_univ_two, weights]

private abbrev σ : Fin 3 → Matrix Qubit Qubit ℂ := ![Qubit.X.val, Qubit.Y.val, Qubit.Z.val]
private abbrev localVec : V := ![0, 0, 1 / 2]
private lemma left_data (i) : (state.m * (σ i ⊗ₖ 1)).trace.re = localVec i := by
  fin_cases i <;> norm_num [state, MState.m, HermitianMat.diagonal, Matrix.trace, Matrix.mul_apply,
    Matrix.one_apply, diagonal_apply, Fintype.sum_prod_type, Fin.sum_univ_two, σ, Qubit.X, Qubit.Y,
    Qubit.Z, kroneckerMap_apply, weights, localVec]
private lemma right_data (i) : (state.m * (1 ⊗ₖ σ i)).trace.re = localVec i := by
  fin_cases i <;> norm_num [state, MState.m, HermitianMat.diagonal, Matrix.trace, Matrix.mul_apply,
    Matrix.one_apply, diagonal_apply, Fintype.sum_prod_type, Fin.sum_univ_two, σ, Qubit.X, Qubit.Y,
    Qubit.Z, kroneckerMap_apply, weights, localVec]
private lemma corr : (of fun i j ↦ (state.m * (σ i ⊗ₖ σ j)).trace.re) = (0 : M) := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [state, MState.m, HermitianMat.diagonal,
    Matrix.trace, Matrix.mul_apply, diagonal_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, σ, Qubit.X,
    Qubit.Y, Qubit.Z, kroneckerMap_apply, weights]

private lemma segment :
    reachable state = {y : V | y 0 = 0 ∧ y 1 = 0 ∧ y 2 ∈ Set.Icc (1 / 3) 1} := by
  let r := 1 - localVec ⬝ᵥ localVec
  have hr : r = 3 / 4 := by norm_num [r, localVec, dotProduct, Fin.sum_univ_three]
  let H : M := 0 - vecMulVec localVec localVec
  let Z : M := diagonal ![0, 0, 1 / 3]
  have shape : Z * Z = r⁻¹ • (H * (1 + r⁻¹ • vecMulVec localVec localVec) * Hᵀ) := by
    rw [hr]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [H, Z, localVec, Matrix.mul_apply, Fin.sum_univ_three,
        vecMulVec_apply, diagonal_apply,
        Matrix.one_apply, Matrix.smul_apply, Function.swap]
  have ps : Z.PosSemidef := posSemidef_diagonal_iff.mpr (by intro i; fin_cases i <;> norm_num)
  have th := reachable_eq_ellipsoid state
  change (let a := fun i ↦ (state.m * (σ i ⊗ₖ 1)).trace.re
          let b := fun i ↦ (state.m * (1 ⊗ₖ σ i)).trace.re
          let T := of fun i j ↦ (state.m * (σ i ⊗ₖ σ j)).trace.re
          let t := 1 - b ⬝ᵥ b
          let h := T - vecMulVec a b
          b ⬝ᵥ b < 1 → reachable state =
            (fun y ↦ t⁻¹ • (a - T *ᵥ b) +
              CFC.sqrt (t⁻¹ • (h * (1 + t⁻¹ • vecMulVec b b) * hᵀ)) *ᵥ y) ''
              {y : V | y ⬝ᵥ y ≤ 1}) at th
  simp only [left_data, right_data, corr] at th
  have h : localVec ⬝ᵥ localVec < 1 := by norm_num [localVec, dotProduct, Fin.sum_univ_three]
  have affine (x : V) : r⁻¹ • (localVec - (0 : M) *ᵥ localVec) + Z *ᵥ x =
      ![0, 0, 2 / 3 + x 2 / 3] := by
    rw [hr]; ext i; fin_cases i <;> norm_num [localVec, Z, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, diagonal_apply]; ring
  rw [th h, CFC.sqrt_unique shape ps.nonneg]
  change (fun x ↦ r⁻¹ • (localVec - (0 : M) *ᵥ localVec) + Z *ᵥ x) '' _ = _
  simp_rw [affine]; ext y; constructor
  · rintro ⟨x, hx, rfl⟩; change x ⬝ᵥ x ≤ 1 at hx
    simp [dotProduct, Fin.sum_univ_three] at hx
    change 0 = 0 ∧ 0 = 0 ∧ 1 / 3 ≤ 2 / 3 + x 2 / 3 ∧ 2 / 3 + x 2 / 3 ≤ 1
    refine ⟨rfl, rfl, ?_, ?_⟩ <;>
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2 + 1), sq_nonneg (x 2 - 1)]
  · rintro ⟨h0, h1, lo, hi⟩; refine ⟨![0, 0, 3 * y 2 - 2], ?_, ?_⟩
    · change _ ⬝ᵥ _ ≤ 1; simp [dotProduct, Fin.sum_univ_three]
      nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
    · ext i; fin_cases i <;> norm_num [h0, h1]; ring

-- The segment is displaced: both endpoints are reachable but the origin is not.
example : ![0, 0, 1 / 3] ∈ reachable state ∧ ![0, 0, 1] ∈ reachable state ∧
    (0 : V) ∉ reachable state := by
  rw [segment]; norm_num [Set.mem_Icc]

/-- A state with imaginary coherence between the two occupied levels. -/
private def phased : Ket (Qubit × Qubit) where
  vec p := if p = (0, 0) then 3 / 5 else if p = (1, 1) then 4 * Complex.I / 5 else 0
  normalized' := by norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, norm_div, norm_mul]

-- Bob's positive X outcome steers Alice to a state with positive Y component, not its conjugate.
example : ![0, 24 / 25, -7 / 25] ∈ reachable (MState.pure phased) := by
  let v : Qubit → ℂ := fun _ ↦ 1
  let P := vecMulVec v (star v)
  have hp : P.PosSemidef := PosSemidef.outer_self_conj v
  let E : HermitianMat Qubit ℂ := (1 / 2 : ℝ) • (⟨P, hp.1⟩ : HermitianMat Qubit ℂ)
  have he : 0 ≤ E := HermitianMat.zero_le_iff.mpr (hp.smul (show 0 ≤ (1 / 2 : ℝ) by norm_num))
  have ef (i j) : E i j = 1 / 2 := by
    change (1 / 2 : ℝ) • (v i * star (v j)) = _; norm_num [v, Complex.real_smul]
  have tr : E.trace = 1 := by
    rw [HermitianMat.trace_eq_re_trace]; norm_num [Matrix.trace, Fin.sum_univ_two, ef]
  refine ⟨E, he, by simpa [tr] using HermitianMat.le_trace_smul_one he, ?_⟩
  let A := ((MState.pure phased).m * ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ E.mat)).traceRight
  have calcA : A = !![(9 / 50 : ℂ), -6 * Complex.I / 25;6 * Complex.I / 25, 8 / 25] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.traceRight, Matrix.mul_apply, MState.pure_apply, Ket.apply, phased,
        Fintype.sum_prod_type, Fin.sum_univ_two, ef, Matrix.one_apply,
        kroneckerMap_apply, Complex.real_smul, map_ofNat, Complex.I_sq] <;> ring_nf; norm_num
  change 0 < A.trace.re ∧ ∀ i, _ = (A * σ i).trace.re / A.trace.re
  rw [calcA]; constructor
  · norm_num [Matrix.trace, Fin.sum_univ_two]
  · intro i; fin_cases i <;> norm_num [σ, Qubit.X, Qubit.Y, Qubit.Z, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_two, Complex.mul_re, Complex.mul_im]

end PhyslibExtTest.QuantumInfo.SteeringEllipsoid
