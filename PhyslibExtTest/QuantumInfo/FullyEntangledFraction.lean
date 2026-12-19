/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.FullyEntangledFraction

open Matrix PhyslibExt.QuantumInfo.FullyEntangledFraction
open scoped Matrix Kronecker ComplexOrder

namespace PhyslibExtTest.QuantumInfo.FullyEntangledFraction

/-- The two-qubit computational basis. -/
private abbrev B := Qubit × Qubit
/-- The identity plus or minus the swap operator. -/
private def A (symm : Bool) : Matrix B B ℂ := of fun p q ↦
  (if p = q then 1 else 0) + (if p = q.swap then (if symm then 1 else -1) else 0)
/-- Normalizing scale for the Gram matrices of the two signs. -/
private noncomputable def scale (symm : Bool) : ℝ := if symm then 1 / 12 else 1 / 4
/-- Normalized symmetric-subspace mixture or antisymmetric singlet. -/
private noncomputable def state (symm : Bool) : MState B := by
  let X := ((scale symm : ℝ) : ℂ) • (A symm * (A symm)ᴴ)
  have pos : X.PosSemidef := (posSemidef_self_mul_conjTranspose _).smul
    (by cases symm <;> norm_num [scale, Complex.nonneg_iff] : (0 : ℂ) ≤ (scale symm : ℝ))
  refine ⟨⟨X, pos.1⟩, HermitianMat.zero_le_iff.mpr pos, ?_⟩
  change X.trace.re = 1
  cases symm <;> norm_num [X, scale, A, Matrix.smul_apply, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_two, Fintype.sum_prod_type]

private lemma state_mat (s : Bool) : (state s).m = ((scale s : ℝ) : ℂ) • (A s * (A s)ᴴ) := rfl

private lemma corr (s : Bool) : correlationMatrix (state s) =
    (if s then (1 / 3 : ℝ) else -1) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j; cases s <;> fin_cases i <;> fin_cases j <;>
    norm_num [correlationMatrix, state_mat, scale, A, Matrix.smul_apply, Matrix.trace,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply,
      Matrix.kroneckerMap_apply,
      Qubit.X, Qubit.Y, Qubit.Z, Complex.mul_re, Complex.mul_im, Complex.I_sq]

-- Each singular value of a scalar 3-by-3 matrix is the absolute value of its scalar.
private lemma vals (c : ℝ) (i : Fin 3) :
    (c • (1 : Matrix (Fin 3) (Fin 3) ℝ)).toEuclideanLin.singularValues i = |c| := by
  let T := (c • (1 : Matrix (Fin 3) (Fin 3) ℝ)).toEuclideanLin
  let H := T.isSymmetric_adjoint_comp_self
  let b := H.eigenvectorBasis finrank_euclideanSpace_fin
  have Tact : T = c • LinearMap.id := by change Matrix.toLpLin 2 2 _ = _; rw [map_smul, toLpLin_one]
  have e := H.apply_eigenvectorBasis finrank_euclideanSpace_fin i
  have eq : c ^ 2 • b i = (H.eigenvalues finrank_euclideanSpace_fin i) • b i := by
    calc _ = T.adjoint (T (b i)) := by simp [Tact, smul_smul, pow_two]
         _ = _ := e
  have ev := (smul_left_injective ℝ (b.toBasis.ne_zero i)) eq
  have sq := T.sq_singularValues_fin finrank_euclideanSpace_fin i
  exact (sq_eq_sq₀ (T.singularValues_nonneg i) (abs_nonneg c)).mp (by rw [sq, ← ev, sq_abs])

private lemma scalar_max (ρ : MState B) (c : ℝ)
    (hT : correlationMatrix ρ = c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    IsGreatest (overlaps ρ) ((1 + |c| + |c| + (if c ^ 3 ≤ 0 then |c| else -|c|)) / 4) := by
  let K := c • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have h := isGreatest_overlap ρ; dsimp only at h; rw [hT] at h
  change IsGreatest _ ((1 + K.toEuclideanLin.singularValues 0 + K.toEuclideanLin.singularValues 1 +
    (if K.det ≤ 0 then K.toEuclideanLin.singularValues 2 else -(K.toEuclideanLin.singularValues 2)))
    / 4) at h
  have eq (i : Fin 3) : K.toEuclideanLin.singularValues i = |c| := vals c i
  have det : K.det = c ^ 3 := by simp [K]
  rwa [show K.toEuclideanLin.singularValues 0 = |c| from eq 0,
    show K.toEuclideanLin.singularValues 1 = |c| from eq 1,
    show K.toEuclideanLin.singularValues 2 = |c| from eq 2, det] at h

-- T=I/3 has positive determinant: omitting the sign correction would incorrectly give 1/2.
-- T=−I has negative determinant and the optimizing ket for the singlet reaches overlap one.
example : IsGreatest (overlaps (state true)) (1 / 3) ∧ IsGreatest (overlaps (state false)) 1 := by
  constructor
  · convert scalar_max (state true) (1 / 3) (corr true) using 1; norm_num
  · convert scalar_max (state false) (-1) (corr false) using 1; norm_num

-- The maximally mixed state checks the singular case and the factor 1/4.
example : IsGreatest (overlaps (MState.uniform (d := B))) (1 / 4) := by
  have e : correlationMatrix (MState.uniform (d := B)) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [correlationMatrix, MState.uniform, MState.ofClassical, MState.m,
        ProbDistribution.uniform,
        ProbDistribution.mk', ProbDistribution.funlike_apply, Matrix.trace, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Qubit.X, Qubit.Y, Qubit.Z,
        Matrix.kroneckerMap_apply]
  have h := isGreatest_overlap (MState.uniform (d := B))
  dsimp only at h; rw [e] at h; simpa using h

/-- A local phase rotation of the Bell state, with a nondiagonal correlation matrix. -/
private noncomputable def phased : Ket B where
  vec p := (if p = (0, 0) then 1 else if p = (1, 1) then Complex.I else 0) / (Real.sqrt 2 : ℂ)
  normalized' := by norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, norm_div, div_pow]

private lemma phased_mat (p q : B) : (MState.pure phased).m p q =
    (if p = (0, 0) then 1 else if p = (1, 1) then Complex.I else 0) *
      (if q = (0, 0) then 1 else if q = (1, 1) then -Complex.I else 0) / 2 := by
  rw [MState.pure_apply]; change (_ / _) * (starRingEnd ℂ) (_ / _) = _
  rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm]; congr 1
  · split_ifs <;> simp
  · exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)

-- The nonreal coherence yields Tₓᵧ=1, Tₓₓ=0. The actual ket is admissible and attains overlap 1.
example : correlationMatrix (MState.pure phased) 0 1 = 1 ∧
    correlationMatrix (MState.pure phased) 0 0 = 0 ∧ 1 ∈ overlaps (MState.pure phased) := by
  refine ⟨?_, ?_, phased, ?_, ?_⟩
  · simp only [correlationMatrix, Matrix.of_apply, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, phased_mat]
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, Qubit.X, Qubit.Y, Matrix.kroneckerMap_apply,
      Complex.I_sq]
  · simp only [correlationMatrix, Matrix.of_apply, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, phased_mat]
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, Qubit.X, Matrix.kroneckerMap_apply]
  · apply MState.ext_m; ext i j
    change (∑ k : Qubit, (MState.pure phased).m (i, k) (j, k)) =
      (Matrix.diagonal _ : Matrix _ _ ℂ) i j
    simp_rw [phased_mat]; fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_two, Complex.I_sq,
      ProbDistribution.uniform, ProbDistribution.mk', ProbDistribution.funlike_apply]
  · rw [MState.pure_mul_self]; exact (congrArg Complex.re (MState.pure phased).tr').symm

end PhyslibExtTest.QuantumInfo.FullyEntangledFraction
