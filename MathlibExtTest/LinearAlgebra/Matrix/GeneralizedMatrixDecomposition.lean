/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Matrix.GeneralizedMatrixDecomposition

/-!
# Tests for generalized matrix decomposition

The two weighted examples distinguish the sample and variable metrics. The singular example
separates minimizing the objective from solving both unweighted vector equations.
-/

@[expose] public section

noncomputable section

namespace Matrix.GeneralizedMatrixDecomposition.Tests

open EckartYoungFrobenius
open scoped MatrixOrder

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
private abbrev data : Mat := !![0, 1; 2, 0]
private abbrev sampleMetric : Mat := diagonal ![4, 1]
private abbrev variableMetric : Mat := diagonal ![1, 9]
private abbrev left : Mat := diagonal ![1 / 2, 1]
private abbrev right : Mat := !![0, 1; 1 / 3, 0]
private abbrev values : Fin 2 → ℝ := ![6, 2]

private theorem sample_pd : sampleMetric.PosDef :=
  PosDef.diagonal (by intro i; fin_cases i <;> norm_num)

private theorem variable_pd : variableMetric.PosDef :=
  PosDef.diagonal (by intro i; fin_cases i <;> norm_num)

private theorem feasible : IsGMDFeasible sampleMetric variableMetric left values right := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [left, sampleMetric, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply, one_apply]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [right, variableMetric, Matrix.mul_apply, Fin.sum_univ_two,
        diagonal_apply, one_apply]
  · intro k; fin_cases k <;> norm_num [values]

private theorem data_dual : data * variableMetric * right = left * diagonal values ∧
    right * diagonal values = dataᵀ * sampleMetric * left := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [data, variableMetric, right, left, values, sampleMetric, Matrix.mul_apply,
      Fin.sum_univ_two, diagonal_apply, vecMul, dotProduct]

example : data * variableMetric * dataᵀ * sampleMetric * left = left * diagonal values ^ 2 :=
  eigen_equation_of_duality data_dual.1 data_dual.2

example : weightedFrobSq sampleMetric variableMetric data = 40 := by
  norm_num [weightedFrobSq, sampleMetric, variableMetric, data, trace, diag, Matrix.mul_apply,
    Fin.sum_univ_two, diagonal_apply, vecMul, dotProduct]

example : frobSq (CFC.sqrt sampleMetric * data * CFC.sqrt variableMetric) = 40 := by
  rw [← weightedFrobSq_eq_frobSq_sqrt sample_pd.posSemidef variable_pd.posSemidef]
  norm_num [weightedFrobSq, sampleMetric, variableMetric, data, trace, diag, Matrix.mul_apply,
    Fin.sum_univ_two, diagonal_apply, vecMul, dotProduct]

example : weightedFrobSq 1 1 data = 5 := by
  rw [weightedFrobSq_one_one]
  norm_num [frobSq, data, Fin.sum_univ_two]

example : weightedFrobSq sampleMetric variableMetric (data - left * diagonal values * rightᵀ) =
    weightedFrobSq sampleMetric variableMetric data -
      2 * ∑ k, values k * (leftᵀ * sampleMetric * data * variableMetric * right) k k +
      ∑ k, values k ^ 2 :=
  weightedFrobSq_sub_expansion sample_pd.isHermitian variable_pd.isHermitian feasible.1
    feasible.2.1 data

example : (data * variableMetric * dataᵀ * sampleMetric).trace =
    (dataᵀ * sampleMetric * data * variableMetric).trace := trace_kernel_cycle ..

example : (36 : ℝ) ∈ spectrum ℝ (data * variableMetric * dataᵀ * sampleMetric) ↔
    (36 : ℝ) ∈ spectrum ℝ (dataᵀ * sampleMetric * data * variableMetric) :=
  mem_spectrum_kernel_cycle (by norm_num) ..

private abbrev centered : Matrix (Fin 3) (Fin 2) ℝ := !![-1, 0; 0, 1; 1, -1]

example : sqEuclideanDistMatrix centered = !![0, 2, 5; 2, 0, 5; 5, 5, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [sqEuclideanDistMatrix, centered, Fin.sum_univ_two]

example : (-(1 / 2 : ℝ)) • (centeringMatrix 3 * sqEuclideanDistMatrix centered *
    centeringMatrix 3) = centered * centeredᵀ := by
  apply double_center_sqEuclideanDist_of_centered (by decide)
  intro k; fin_cases k <;> norm_num [centered, Fin.sum_univ_succ]

example : (-(1 / 2 : ℝ)) • (centeringMatrix 2 * sqEuclideanDistMatrix data * centeringMatrix 2) =
    (centeringMatrix 2 * data) * (centeringMatrix 2 * data)ᵀ :=
  double_center_sqEuclideanDist (by decide) data

private abbrev covData : Mat := !![0, 2; 1, 0]
private abbrev loadings : Mat := !![0, 1; 1, 0]
private abbrev covValues : Fin 2 → ℝ := ![4, 1]

private theorem cov_feasible : IsGMDFeasible sampleMetric 1 left covValues loadings := by
  refine ⟨feasible.1, ?_, ?_⟩
  · rw [Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [loadings, Matrix.mul_apply, Fin.sum_univ_two, one_apply]
  · intro k; fin_cases k <;> norm_num [covValues]

private theorem cov_dual : covData * (1 : Mat) * loadings = left * diagonal covValues := by
  rw [Matrix.mul_one]
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [covData, loadings, left, covValues, Matrix.mul_apply, Fin.sum_univ_two,
      diagonal_apply]

private theorem cov_energy : weightedFrobSq sampleMetric 1 covData = 17 := by
  norm_num [weightedFrobSq, sampleMetric, covData, trace, diag, Matrix.mul_apply,
    Fin.sum_univ_two, diagonal_apply, vecMul, dotProduct, vecHead, vecTail, Function.swap]

private theorem cov_residual : weightedFrobSq sampleMetric 1
    (covData - left * diagonal covValues * loadingsᵀ) = 0 := by
  rw [residual_eq_sub_component_energy sample_pd.isHermitian isHermitian_one cov_feasible cov_dual,
    cov_energy]
  norm_num [Fin.sum_univ_two, covValues]

example : biplotSampleCoords loadings ![3, 5] = ![5, 3] := by
  funext k; fin_cases k <;> norm_num [biplotSampleCoords_apply, loadings, col, dotProduct,
    Fin.sum_univ_two]

example : biplotVarCoords loadings 0 = ![0, 1] := by
  funext k; fin_cases k <;> norm_num [loadings]

example : explainedFraction covValues (by decide : 1 ≤ 2) (weightedFrobSq sampleMetric 1 covData) =
    16 / 17 := by norm_num [explainedFraction, covValues, cov_energy, Fin.sum_univ_succ]

example : explainedFraction covValues (le_refl 2) (weightedFrobSq sampleMetric 1 covData) ∈
    Set.Icc 0 1 :=
  explainedFraction_mem_Icc (le_refl 2) sample_pd.posSemidef (cov_energy ▸ by norm_num)
    (residual_eq_sub_component_energy sample_pd.isHermitian isHermitian_one cov_feasible cov_dual)

example : weightedFrobSq sampleMetric 1 covData = ∑ k, covValues k ^ 2 :=
  full_energy_eq_sum sample_pd.posSemidef cov_feasible cov_residual

example : (∑ k, covValues k ^ 2) = ∑ j, ∑ k, loadings j k ^ 2 * covValues k ^ 2 :=
  sum_variable_energies (by simpa using cov_feasible.2.1) covValues

example : variableShare loadings covValues (weightedFrobSq sampleMetric 1 covData) =
    ![1 / 17, 16 / 17] := by
  funext j; fin_cases j <;> norm_num [variableShare, loadings, covValues, cov_energy,
    Fin.sum_univ_two]

example : ∑ j, variableShare loadings covValues (weightedFrobSq sampleMetric 1 covData) j = 1 :=
  (variableShares_partition sample_pd.posSemidef cov_feasible cov_residual
    (cov_energy ▸ by norm_num)).2

private abbrev proj : Mat := diagonal ![1, 0]
private abbrev axis : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
private abbrev shifted : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]

private theorem proj_psd : proj.PosSemidef :=
  posSemidef_diagonal_iff.mpr (by intro i; fin_cases i <;> norm_num)

private theorem proj_sq : proj * proj = proj := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [proj, diagonal_mul_diagonal, diagonal_apply]

private theorem proj_rank : (whiten proj 1 (1 : Mat)).rank = 1 := by
  rw [whiten, CFC.sqrt_one, Matrix.mul_one, Matrix.mul_one, CFC.sqrt_unique proj_sq proj_psd.nonneg,
    rank_diagonal, Fintype.card_subtype, Finset.univ_fin2]
  norm_num [Finset.filter_insert, Finset.filter_singleton]

private abbrev oneRank : 1 ≤ (whiten proj 1 (1 : Mat)).rank := proj_rank.ge

example : let U := canonicalLeft proj 1 (1 : Mat) oneRank
          let V := canonicalRight proj 1 (1 : Mat) oneRank
          let S := componentValues (whiten proj 1 (1 : Mat)) 1
          IsGMDFeasible proj 1 U S V ∧ (∀ k, 0 < S k) ∧ Antitone S :=
  canonical_feasible proj_psd PosSemidef.one oneRank

example : let U := canonicalLeft proj 1 (1 : Mat) oneRank
          let V := canonicalRight proj 1 (1 : Mat) oneRank
          let D := diagonal (componentValues (whiten proj 1 (1 : Mat)) 1)
          V = U * D ∧ V * D = proj * U ∧ proj * U = U * D ^ 2 := by
  simpa using canonical_duality proj_psd PosSemidef.one oneRank

example : let U := canonicalLeft proj 1 (1 : Mat) oneRank
          let V := canonicalRight proj 1 (1 : Mat) oneRank
          let S := componentValues (whiten proj 1 (1 : Mat)) 1
          weightedFrobSq proj 1 (1 - U * diagonal S * Vᵀ) = 0 := by
  have he (q : ℕ) (hq : q = (whiten proj 1 (1 : Mat)).rank) :
      weightedFrobSq proj 1 ((1 : Mat) - canonicalLeft proj 1 1 hq.le *
        diagonal (componentValues (whiten proj 1 (1 : Mat)) q) *
        (canonicalRight proj 1 1 hq.le)ᵀ) = 0 := by
    subst q
    exact canonical_full_residual proj_psd PosSemidef.one _
  exact he 1 proj_rank.symm

/-- For centered data and a singular metric, a feasible global minimizer can fail Proposition 1(a).
The second entry of the fitted left vector is invisible to the objective. -/
theorem singular_minimizer_counterexample :
    let X : Matrix (Fin 2) (Fin 1) ℝ := !![1; -1]
    let H := diagonal ![(1 : ℝ), 0]
    let U : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let V : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S : Fin 1 → ℝ := fun _ ↦ 1
    (∀ k, ∑ i, X i k = 0) ∧ IsGMDFeasible H 1 U S V ∧
      weightedFrobSq H 1 (X - U * diagonal S * Vᵀ) = 0 ∧
      (∀ M, weightedFrobSq H 1 (X - U * diagonal S * Vᵀ) ≤ weightedFrobSq H 1 (X - M)) ∧
      X * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Xᵀ * H * U ≠ U * diagonal S ^ 2 := by
  dsimp only
  let X : Matrix (Fin 2) (Fin 1) ℝ := !![1; -1]
  have hf : IsGMDFeasible proj 1 axis (fun _ ↦ 1) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine ⟨?_, by simp, fun _ ↦ zero_le_one⟩
    ext i j; fin_cases i; fin_cases j
    norm_num [proj, axis, Matrix.mul_apply, diagonal_apply, Fin.sum_univ_two, vecMul, dotProduct]
  have hz : weightedFrobSq proj 1 (X - axis) = 0 := by
    norm_num [weightedFrobSq, X, proj, axis, trace, diag, Matrix.mul_apply, diagonal_apply,
      Fin.sum_univ_two, Fin.sum_univ_succ, vecMul, dotProduct]
  have hfit : axis * diagonal (fun _ : Fin 1 ↦ (1 : ℝ)) * (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ =
      axis := by rw [diagonal_one, transpose_one, Matrix.mul_one, Matrix.mul_one]
  refine ⟨?_, hf, ?_, ?_, ?_⟩
  · intro k; fin_cases k; norm_num [Fin.sum_univ_two]
  · rw [hfit]; exact hz
  · intro M
    rw [hfit, hz]
    exact weightedFrobSq_nonneg proj_psd PosSemidef.one (X - M)
  · intro he
    have hx := congrArg (fun B : Matrix (Fin 2) (Fin 1) ℝ ↦ B 1 0) he
    norm_num [Matrix.mul_apply, diagonal_apply, Fin.sum_univ_two, Fin.sum_univ_succ,
      vecMul, dotProduct, vecHead, vecTail, Function.swap] at hx

private theorem data_rank : data.rank = 2 := by
  apply (rank_of_isUnit data _).trans (Fintype.card_fin 2)
  apply (Matrix.isUnit_iff_isUnit_det data).mpr
  norm_num [data, det_fin_two]

private theorem weighted_rank : (whiten sampleMetric variableMetric data).rank = 2 :=
  (rank_whiten_of_posDef sample_pd variable_pd data).trans data_rank

example : weightedFrobSq sampleMetric variableMetric (data - left * diagonal values * rightᵀ) =
    0 := by
  rw [residual_eq_sub_component_energy sample_pd.isHermitian variable_pd.isHermitian feasible
    data_dual.1]
  norm_num [weightedFrobSq, sampleMetric, variableMetric, data, trace, diag, Matrix.mul_apply,
    Fin.sum_univ_two, diagonal_apply, vecMul, dotProduct, values]

private theorem trunc_rank : 1 ≤ (whiten sampleMetric variableMetric data).rank := by
  rw [weighted_rank]; decide

-- A genuine truncation: one positive component retained, one discarded.
example : let A := whiten sampleMetric variableMetric data
          let h : 1 ≤ A.rank := trunc_rank
          let Y := canonicalLeft sampleMetric variableMetric data h *
            diagonal (componentValues A 1) * (canonicalRight sampleMetric variableMetric data h)ᵀ
          weightedFrobSq sampleMetric variableMetric (data - Y) = singularTailSq A 1 ∧
            ∀ M : Mat, M.rank ≤ 1 → weightedFrobSq sampleMetric variableMetric (data - Y) ≤
              weightedFrobSq sampleMetric variableMetric (data - M) :=
  canonical_optimal sample_pd.posSemidef variable_pd.posSemidef (trunc_rank)

example : ∃ (U V : Matrix (Fin 2) (Fin 1) ℝ) (s : Fin 1 → ℝ),
    IsGMDFeasible sampleMetric variableMetric U s V ∧ 0 < s 0 ∧
    data * variableMetric * dataᵀ * sampleMetric * U = U * diagonal s ^ 2 := by
  obtain ⟨U, s, V, hf, hs, _, _, _, he, _⟩ := exists_gmd sample_pd.posSemidef
    variable_pd.posSemidef (X := data) (q := 1) (trunc_rank)
  exact ⟨U, V, s, hf, hs 0, he⟩

example : ∃ (U : Matrix (Fin 2) (Fin 1) ℝ) (s : Fin 1 → ℝ) (V : Matrix (Fin 2) (Fin 1) ℝ),
    Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ s = componentValues data 1 ∧ (∀ k, 0 < s k) ∧ Antitone s ∧
    U * diagonal s * Vᵀ = truncSVD data 1 ∧
    weightedFrobSq 1 1 (data - U * diagonal s * Vᵀ) = singularTailSq data 1 :=
  identity_gmd data (by rw [data_rank]; decide)

example : (shifted * diagonal (fun _ : Fin 1 ↦ (1 : ℝ)) * axisᵀ).rank ≤ 1 :=
  reconstruction_rank_le shifted _ axis

-- The alternative left representative differs from the eigenvector by an actual kernel vector.
example : shifted ≠ axis ∧ proj * (shifted - axis) = 0 ∧ proj * axis = axis := by
  refine ⟨fun he ↦ ?_, ?_, ?_⟩
  · have hx := congrArg (fun B : Matrix (Fin 2) (Fin 1) ℝ ↦ B 1 0) he
    norm_num [shifted, axis] at hx
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [proj, shifted, axis, diagonal_mul]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [proj, axis, diagonal_mul]

example : explainedFraction covValues (le_refl 2) (weightedFrobSq sampleMetric 1 covData) = 1 := by
  norm_num [explainedFraction, covValues, cov_energy, Fin.sum_univ_two]

example : explainedFraction (componentValues (whiten sampleMetric 1 covData) 2) (le_refl 2)
    (weightedFrobSq sampleMetric 1 covData) ∈ Set.Icc 0 1 := by
  apply canonical_explainedFraction sample_pd.posSemidef _ _ (cov_energy ▸ by norm_num)
  rw [rank_whiten_of_posDef sample_pd PosDef.one, rank_of_isUnit covData]
  · decide
  · apply (Matrix.isUnit_iff_isUnit_det covData).mpr
    norm_num [covData, det_fin_two]

example : let A := whiten proj 1 (1 : Mat)
          let c := (componentValues A 1 0)⁻¹
          (canonicalLeft proj 1 1 oneRank).col 0 = c • (rightBlock A oneRank).col 0 ∧
          (canonicalRight proj 1 1 oneRank).col 0 = c • (proj *ᵥ (leftBlock A oneRank).col 0) := by
  simpa only [CFC.sqrt_one, CFC.sqrt_unique proj_sq proj_psd.nonneg, transpose_one,
    Matrix.one_mul, one_mulVec] using canonical_columns oneRank 0

example : biplotVarCoords loadings 1 0 = 1 := (biplotVarCoords_apply loadings 1 0).trans rfl

-- With both metrics and the transformed data zero the construction still admits zero components.
example : ∃ (U V : Matrix (Fin 2) (Fin 0) ℝ) (S : Fin 0 → ℝ),
    IsGMDFeasible (0 : Mat) 0 U S V ∧ weightedFrobSq 0 0 (data - U * diagonal S * Vᵀ) = 0 := by
  obtain ⟨U, S, V, hf, _⟩ := exists_gmd (X := data) (H := (0 : Mat)) (R := (0 : Mat))
    PosSemidef.zero PosSemidef.zero (Nat.zero_le _)
  exact ⟨U, V, S, hf, by simp [weightedFrobSq]⟩

private abbrev nullData : Matrix (Fin 3) (Fin 1) ℝ := !![0; 1; -1]
private abbrev nullMetric : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 0, 0]

private theorem nullMetric_psd : nullMetric.PosSemidef :=
  posSemidef_diagonal_iff.mpr (by intro i; fin_cases i <;> norm_num)

private theorem nullMetric_rank : nullMetric.rank = 1 := by
  rw [rank_diagonal, Fintype.card_subtype,
    show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]
  norm_num [Finset.filter_insert, Finset.filter_singleton]

private theorem whiten_nullData : whiten nullMetric 1 nullData = 0 := by
  have hid : nullMetric * nullMetric = nullMetric := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [nullMetric, diagonal_mul_diagonal, diagonal_apply]
  rw [whiten, CFC.sqrt_unique hid nullMetric_psd.nonneg, CFC.sqrt_one, Matrix.mul_one]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [nullMetric, nullData, diagonal_mul]

-- The positive-component theorem cannot supply this one-column global minimizer: effective
-- rank is zero despite the rank-one metric. The data are nonzero and column-centered.
example : (∀ k, ∑ i, nullData i k = 0) ∧ nullData ≠ 0 ∧ (whiten nullMetric 1 nullData).rank = 0 ∧
    ∃ (U : Matrix (Fin 3) (Fin 1) ℝ) (S : Fin 1 → ℝ) (V : Matrix (Fin 1) (Fin 1) ℝ),
      IsGMDFeasible nullMetric 1 U S V ∧ S = 0 ∧
      weightedFrobSq nullMetric 1 (nullData - U * diagonal S * Vᵀ) = 0 ∧
      ∀ M, M.rank ≤ 1 → weightedFrobSq nullMetric 1 (nullData - U * diagonal S * Vᵀ) ≤
        weightedFrobSq nullMetric 1 (nullData - M) := by
  have hr : (whiten nullMetric 1 nullData).rank = 0 := by rw [whiten_nullData, rank_zero]
  refine ⟨?_, ?_, hr, ?_⟩
  · intro k; fin_cases k; norm_num [nullData, Fin.sum_univ_succ]
  · intro he
    have hx := congrArg (fun B : Matrix (Fin 3) (Fin 1) ℝ ↦ B 1 0) he
    norm_num [nullData] at hx
  obtain ⟨U, S, V, hf, _, hs, he, hm⟩ := exists_gmd_of_le_rank nullMetric_psd PosSemidef.one
    nullMetric_rank.ge (by simp [rank_one]) nullData
  refine ⟨U, S, V, hf, ?_, ?_, hm⟩
  · rw [hs, whiten_nullData]; funext k
    simp [componentValues]
  · rw [he, singularTailSq_eq_sum_Ico]; simp

-- A mixed completion retains a genuinely positive component and pads just the second column.
open scoped Matrix.Norms.Frobenius in
example : ∃ (U V : Mat) (S : Fin 2 → ℝ), IsGMDFeasible 1 1 U S V ∧
    0 < S 0 ∧ S 1 = 0 ∧ proj = U * diagonal S * Vᵀ := by
  have hw : whiten 1 1 proj = proj := by simp [whiten, CFC.sqrt_one]
  have hr : Module.finrank ℝ (toEuclideanLin proj).range = 1 := by
    have hp : whiten proj 1 (1 : Mat) = proj := by
      simp [whiten, CFC.sqrt_one, CFC.sqrt_unique proj_sq proj_psd.nonneg]
    rw [toEuclideanLin_eq_toLin_orthonormal, ← rank_eq_finrank_range_toLin, ← hp]
    exact proj_rank
  obtain ⟨U, S, V, hf, _, hs, _, hm⟩ := exists_gmd_of_le_rank (H := (1 : Mat)) (R := (1 : Mat))
    (q := 2) PosSemidef.one PosSemidef.one (by simp [rank_one]) (by simp [rank_one]) proj
  rw [hw] at hs
  refine ⟨U, V, S, hf, ?_, ?_, ?_⟩
  · rw [hs]; apply (toEuclideanLin proj).singularValues_pos_iff_lt_finrank_range.mpr
    rw [hr]; decide
  · rw [hs]; apply (toEuclideanLin proj).singularValues_eq_zero_iff_le_finrank_range.mpr
    rw [hr]; decide
  · have hb := hm proj (by simpa using proj.rank_le_card_width)
    rw [sub_self, weightedFrobSq_one_one, frobSq_eq_norm_sq, weightedFrobSq_one_one,
      frobSq_eq_norm_sq, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hb
    exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp
      (le_antisymm hb (sq_nonneg _))))

end Matrix.GeneralizedMatrixDecomposition.Tests
