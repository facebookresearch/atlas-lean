/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.DavisKahan
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.UnitaryGroup
import MathlibExt.Analysis.InnerProductSpace.HoffmanWielandt
import MathlibExt.Analysis.InnerProductSpace.WeylPerturbation
import MathlibExt.Analysis.Matrix.NormalSpectralTheorem
import MathlibExt.LinearAlgebra.Matrix.RealSVD
import Mathlib.Tactic

/-!
# Tests for Davis–Kahan population-gap bounds

The tests derive exact alignment for zero perturbation on any admissible selected
block, including both endpoints and interior blocks. A concrete two-dimensional
population with eigenvalues `3` and `1` tests the full-space conclusion with opposite
frames. The theorem's sharpness clauses supply strict counterexamples for sine
constant `1` and alignment constant `2`. A rational rotation of the leading
eigenvector gives a nonzero perturbation and tests both bounds with the population
gap `2` on a proper one-column block. A three-dimensional population with
eigenvalues `5`, `3`, and `1` and a rational rotation tests both bounds on columns
`2`–`3`, with a nonzero perturbation and the left population gap `2`. The same perturbation
tests both bounds on the middle column `2` alone, an interior block whose left and right
population gaps, both `2`, are each a hypothesis of the theorem.
-/

namespace MathlibExtTest.Analysis.DavisKahan

open Matrix WithLp
open scoped Matrix.Norms.Frobenius

example
    {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (hS : S.IsHermitian)
    (ev : Fin p → ℝ)
    (hev : ev = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS).eigenvalues
      finrank_euclideanSpace_fin)
    (r s d : ℕ) (hr : 1 ≤ r) (hrs : r ≤ s) (hsp : s ≤ p) (hd : d = s - r + 1)
    (δ : ℝ) (hδ : 0 < δ)
    (hgap_left : ∀ _ : 1 < r, δ ≤
      ev ⟨r - 2, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le
        Nat.zero_lt_one hr) Nat.zero_lt_two) (Nat.le_trans hrs hsp)⟩ -
      ev ⟨r - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le
        Nat.zero_lt_one hr) Nat.zero_lt_one) (Nat.le_trans hrs hsp)⟩)
    (hgap_right : ∀ (hlt : s < p), δ ≤
      ev ⟨s - 1, Nat.lt_of_le_of_lt (Nat.sub_le s 1) hlt⟩ - ev ⟨s, hlt⟩)
    (V Vhat : Matrix (Fin p) (Fin d) ℝ)
    (hV : Vᵀ * V = 1) (hVhat : Vhatᵀ * Vhat = 1)
    (heigV : ∀ j : Fin d, S *ᵥ (fun i => V i j) =
      ev ⟨r - 1 + j.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq j.isLt hd) (r - 1))
        (Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc (r - 1) (s - r) 1).symm.trans
          ((Nat.add_right_comm (r - 1) (s - r) 1).trans
            ((congrArg (· + (s - r)) (Nat.sub_add_cancel hr)).trans
              (Nat.add_sub_cancel' hrs))))) hsp)⟩ • (fun i => V i j))
    (heigVhat : ∀ j : Fin d, S *ᵥ (fun i => Vhat i j) =
      ev ⟨r - 1 + j.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq j.isLt hd) (r - 1))
        (Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc (r - 1) (s - r) 1).symm.trans
          ((Nat.add_right_comm (r - 1) (s - r) 1).trans
            ((congrArg (· + (s - r)) (Nat.sub_add_cancel hr)).trans
              (Nat.add_sub_cancel' hrs))))) hsp)⟩ • (fun i => Vhat i j)) :
    ‖Matrix.diagonal (fun j : Fin d => Real.sin (Real.arccos
      ((Matrix.toEuclideanLin (Vhatᵀ * V)).singularValues j.val)))‖ = 0 ∧
      ∃ O : Matrix (Fin d) (Fin d) ℝ, O ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
        Vhat * O = V := by
  obtain ⟨hs, ⟨O, hOm, hO⟩, _⟩ :=
    MathlibExt.Analysis.DavisKahan.davis_kahan_sin_theta_population_gap
      S S hS hS ev ev hev hev r s d hr hrs hsp hd δ hδ hgap_left hgap_right
      V Vhat hV hVhat heigV heigVhat
  have hs0 : ‖Matrix.diagonal (fun j : Fin d => Real.sin (Real.arccos
      ((Matrix.toEuclideanLin (Vhatᵀ * V)).singularValues j.val)))‖ ≤ 0 := by
    simpa only [sub_self, map_zero, norm_zero, mul_zero, min_self, zero_div] using hs
  have ho0 : ‖Vhat * O - V‖ ≤ 0 := by
    simpa only [sub_self, map_zero, norm_zero, mul_zero, min_self, zero_div] using hO
  exact ⟨le_antisymm hs0 (norm_nonneg _), O, hOm,
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ho0 (norm_nonneg _)))⟩

private def population : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, 1]
private theorem population_hermitian : population.IsHermitian := isHermitian_diagonal _
private noncomputable def eigenvalues : Fin 2 → ℝ :=
  (isSymmetric_toEuclideanLin_iff.mpr population_hermitian).eigenvalues
    finrank_euclideanSpace_fin
private noncomputable def frame : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
  ((isSymmetric_toEuclideanLin_iff.mpr population_hermitian).eigenvectorBasis
    finrank_euclideanSpace_fin j) i
private theorem frame_gram : frameᵀ * frame = 1 := by
  ext i j
  change (∑ k, frame k i * frame k j) = if i = j then 1 else 0
  simpa only [frame, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply,
    star_trivial, eq_comm] using
      (orthonormal_iff_ite.mp
        ((isSymmetric_toEuclideanLin_iff.mpr population_hermitian).eigenvectorBasis
          finrank_euclideanSpace_fin).orthonormal) j i
private theorem frame_eigen (j : Fin 2) :
    population *ᵥ (fun i => frame i j) = eigenvalues j • (fun i => frame i j) := by
  ext i
  have h := (isSymmetric_toEuclideanLin_iff.mpr population_hermitian).apply_eigenvectorBasis
    finrank_euclideanSpace_fin j
  simpa only [frame, eigenvalues, Matrix.toLpLin_apply, PiLp.smul_apply, Pi.smul_apply,
    ← RCLike.real_smul_eq_coe_smul (K := ℝ)] using
      congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x i) h
private theorem negative_frame_gram : (-frame)ᵀ * (-frame) = 1 := by
  simpa only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg] using frame_gram
private theorem negative_frame_eigen (j : Fin 2) :
    population *ᵥ (fun i => (-frame) i j) = eigenvalues j • (fun i => (-frame) i j) := by
  change population *ᵥ -(fun i => frame i j) = eigenvalues j • -(fun i => frame i j)
  rw [Matrix.mulVec_neg, frame_eigen, smul_neg]
private def sine_counterexample (C : ℝ) : Prop :=
    ∃ (p' : ℕ) (S' Shat' : Matrix (Fin p') (Fin p') ℝ)
        (hS' : S'.IsHermitian) (hShat' : Shat'.IsHermitian)
        (ev' evhat' : Fin p' → ℝ)
        (_hev' : ev' = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS').eigenvalues
          finrank_euclideanSpace_fin)
        (_hevhat' : evhat' = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hShat').eigenvalues
          finrank_euclideanSpace_fin)
        (r' s' d' : ℕ) (hr' : 1 ≤ r') (hrs' : r' ≤ s') (hsp' : s' ≤ p')
        (hd' : d' = s' - r' + 1)
        (δ' : ℝ) (_hδ' : 0 < δ')
        (_hgap_left' : ∀ _ : 1 < r', δ' ≤
          ev' ⟨r' - 2, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le
            Nat.zero_lt_one hr') Nat.zero_lt_two) (Nat.le_trans hrs' hsp')⟩ -
          ev' ⟨r' - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le
            Nat.zero_lt_one hr') Nat.zero_lt_one) (Nat.le_trans hrs' hsp')⟩)
        (_hgap_right' : ∀ (hlt : s' < p'), δ' ≤
          ev' ⟨s' - 1, Nat.lt_of_le_of_lt (Nat.sub_le s' 1) hlt⟩ - ev' ⟨s', hlt⟩)
        (V' Vhat' : Matrix (Fin p') (Fin d') ℝ)
        (_hV' : V'ᵀ * V' = 1) (_hVhat' : Vhat'ᵀ * Vhat' = 1)
        (_heigV' : ∀ j : Fin d', S' *ᵥ (fun i => V' i j) =
          ev' ⟨r' - 1 + j.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq j.isLt hd') (r' - 1))
        (Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc (r' - 1) (s' - r') 1).symm.trans
          ((Nat.add_right_comm (r' - 1) (s' - r') 1).trans
            ((congrArg (· + (s' - r')) (Nat.sub_add_cancel hr')).trans
              (Nat.add_sub_cancel' hrs'))))) hsp')⟩ • (fun i => V' i j))
        (_heigVhat' : ∀ j : Fin d', Shat' *ᵥ (fun i => Vhat' i j) =
          evhat' ⟨r' - 1 + j.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq j.isLt hd') (r' - 1))
        (Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc (r' - 1) (s' - r') 1).symm.trans
          ((Nat.add_right_comm (r' - 1) (s' - r') 1).trans
            ((congrArg (· + (s' - r')) (Nat.sub_add_cancel hr')).trans
              (Nat.add_sub_cancel' hrs'))))) hsp')⟩ • (fun i => Vhat' i j)),
        C * min (√(d' : ℝ) *
          ‖(Matrix.toEuclideanLin (Shat' - S')).toContinuousLinearMap‖) ‖Shat' - S'‖ / δ' <
          ‖Matrix.diagonal (fun j : Fin d' => Real.sin (Real.arccos
            ((Matrix.toEuclideanLin (Vhat'ᵀ * V')).singularValues j.val)))‖
private def alignment_counterexample (C : ℝ) : Prop :=
    ∃ (p' : ℕ) (S' Shat' : Matrix (Fin p') (Fin p') ℝ)
        (hS' : S'.IsHermitian) (hShat' : Shat'.IsHermitian)
        (ev' evhat' : Fin p' → ℝ)
        (_hev' : ev' = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS').eigenvalues
          finrank_euclideanSpace_fin)
        (_hevhat' : evhat' = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hShat').eigenvalues
          finrank_euclideanSpace_fin)
        (r' s' d' : ℕ) (hr' : 1 ≤ r') (hrs' : r' ≤ s') (hsp' : s' ≤ p')
        (hd' : d' = s' - r' + 1)
        (δ' : ℝ) (_hδ' : 0 < δ')
        (_hgap_left' : ∀ _ : 1 < r', δ' ≤
          ev' ⟨r' - 2, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le
            Nat.zero_lt_one hr') Nat.zero_lt_two) (Nat.le_trans hrs' hsp')⟩ -
          ev' ⟨r' - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le
            Nat.zero_lt_one hr') Nat.zero_lt_one) (Nat.le_trans hrs' hsp')⟩)
        (_hgap_right' : ∀ (hlt : s' < p'), δ' ≤
          ev' ⟨s' - 1, Nat.lt_of_le_of_lt (Nat.sub_le s' 1) hlt⟩ - ev' ⟨s', hlt⟩)
        (V' Vhat' : Matrix (Fin p') (Fin d') ℝ)
        (_hV' : V'ᵀ * V' = 1) (_hVhat' : Vhat'ᵀ * Vhat' = 1)
        (_heigV' : ∀ j : Fin d', S' *ᵥ (fun i => V' i j) =
          ev' ⟨r' - 1 + j.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq j.isLt hd') (r' - 1))
        (Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc (r' - 1) (s' - r') 1).symm.trans
          ((Nat.add_right_comm (r' - 1) (s' - r') 1).trans
            ((congrArg (· + (s' - r')) (Nat.sub_add_cancel hr')).trans
              (Nat.add_sub_cancel' hrs'))))) hsp')⟩ • (fun i => V' i j))
        (_heigVhat' : ∀ j : Fin d', Shat' *ᵥ (fun i => Vhat' i j) =
          evhat' ⟨r' - 1 + j.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq j.isLt hd') (r' - 1))
        (Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc (r' - 1) (s' - r') 1).symm.trans
          ((Nat.add_right_comm (r' - 1) (s' - r') 1).trans
            ((congrArg (· + (s' - r')) (Nat.sub_add_cancel hr')).trans
              (Nat.add_sub_cancel' hrs'))))) hsp')⟩ • (fun i => Vhat' i j)),
        ∀ O : Matrix (Fin d') (Fin d') ℝ, O ∈ Matrix.orthogonalGroup (Fin d') ℝ →
          C * min (√(d' : ℝ) *
            ‖(Matrix.toEuclideanLin (Shat' - S')).toContinuousLinearMap‖) ‖Shat' - S'‖ / δ' <
            ‖Vhat' * O - V'‖
private theorem full_instance :
    (‖diagonal (fun j : Fin 2 => Real.sin (Real.arccos
      ((Matrix.toEuclideanLin ((-frame)ᵀ * frame)).singularValues j.val)))‖ = 0 ∧
      ∃ O : Matrix (Fin 2) (Fin 2) ℝ, O ∈ orthogonalGroup (Fin 2) ℝ ∧
        ‖(-frame) * O - frame‖ = 0) ∧
    (∀ C : ℝ, C < 2 → sine_counterexample C) ∧
    ∀ C : ℝ, C < (2 : ℝ) ^ (3 / 2 : ℝ) → alignment_counterexample C := by
  have h :=
    MathlibExt.Analysis.DavisKahan.davis_kahan_sin_theta_population_gap
      population population population_hermitian population_hermitian eigenvalues eigenvalues
      rfl rfl 1 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      1 (by norm_num) (by intro h; omega) (by intro h; omega)
      frame (-frame) frame_gram negative_frame_gram
      (by intro j; simpa only [Nat.sub_self, Nat.zero_add] using frame_eigen j)
      (by intro j; simpa only [Nat.sub_self, Nat.zero_add] using negative_frame_eigen j)
  exact ⟨h.2.2.1 ⟨rfl, rfl⟩, h.2.2.2⟩

example :
    ‖diagonal (fun j : Fin 2 => Real.sin (Real.arccos
      ((Matrix.toEuclideanLin ((-frame)ᵀ * frame)).singularValues j.val)))‖ = 0 ∧
      ∃ O : Matrix (Fin 2) (Fin 2) ℝ, O ∈ orthogonalGroup (Fin 2) ℝ ∧
        ‖(-frame) * O - frame‖ = 0 :=
  full_instance.1

example : sine_counterexample 1 := full_instance.2.1 1 (by norm_num)

example : alignment_counterexample 2 := by
  have h : (2 : ℝ) < (2 : ℝ) ^ (3 / 2 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by norm_num : (1 : ℝ) < 3 / 2)
  exact full_instance.2.2 2 h

private noncomputable def rotated_population : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1777 / 625, 336 / 625; 336 / 625, 723 / 625]
private def leading_frame : Matrix (Fin 2) (Fin 1) ℝ := fun i _ => if i = 0 then 1 else 0
private noncomputable def rotated_frame : Matrix (Fin 2) (Fin 1) ℝ :=
  fun i _ => if i = 0 then 24 / 25 else 7 / 25
private theorem two_dimensional_eigenvalues (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : M.IsHermitian) (htrace : M.trace = 4) (hdet : M.det = 3) :
    (isSymmetric_toEuclideanLin_iff.mpr hM).eigenvalues
      finrank_euclideanSpace_fin = ![3, 1] := by
  let hT := isSymmetric_toEuclideanLin_iff.mpr hM
  let ev := hT.eigenvalues finrank_euclideanSpace_fin
  have ht := LinearMap.IsSymmetric.trace_eq_sum_eigenvalues finrank_euclideanSpace_fin hT
  have hd := hT.det_eq_prod_eigenvalues finrank_euclideanSpace_fin
  have htM : LinearMap.trace ℝ _ M.toEuclideanLin = 4 := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
    exact htrace
  have hdM : M.toEuclideanLin.det = 3 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
    exact hdet
  change LinearMap.trace ℝ _ M.toEuclideanLin = ∑ i, ev i at ht
  change M.toEuclideanLin.det = ∏ i, ev i at hd
  rw [htM, Fin.sum_univ_two] at ht
  rw [hdM, Fin.prod_univ_two] at hd
  have hord : ev 1 ≤ ev 0 := hT.eigenvalues_antitone _ (by decide)
  have hzero : ev 0 = 3 := by nlinarith
  have hone : ev 1 = 1 := by linarith
  change ev = ![3, 1]
  funext i
  fin_cases i
  · exact hzero
  · exact hone
private theorem proper_block_bounds :
    rotated_population ≠ population ∧
    ‖diagonal (fun j : Fin 1 => Real.sin (Real.arccos
      ((Matrix.toEuclideanLin (rotated_frameᵀ * leading_frame)).singularValues j.val)))‖ ≤
        (4 / 5 : ℝ) ∧
    ∃ O : Matrix (Fin 1) (Fin 1) ℝ, O ∈ orthogonalGroup (Fin 1) ℝ ∧
      ‖rotated_frame * O - leading_frame‖ ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * (2 / 5) := by
  have hS := population_hermitian
  have hShat : rotated_population.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [rotated_population]
  have hev := two_dimensional_eigenvalues population hS
    (by norm_num [population, Matrix.trace, Fin.sum_univ_two])
    (by norm_num [population, Matrix.det_fin_two])
  have hevhat := two_dimensional_eigenvalues rotated_population hShat
    (by norm_num [rotated_population, Matrix.trace, Fin.sum_univ_two])
    (by norm_num [rotated_population, Matrix.det_fin_two])
  have hV : leading_frameᵀ * leading_frame = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [leading_frame, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Fin.sum_univ_two]
  have hVhat : rotated_frameᵀ * rotated_frame = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [rotated_frame, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Fin.sum_univ_two]
  have h :=
    MathlibExt.Analysis.DavisKahan.davis_kahan_sin_theta_population_gap
      population rotated_population hS hShat ![3, 1] ![3, 1] hev.symm hevhat.symm
      1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      2 (by norm_num) (by intro h; omega) (by intro h; norm_num)
      leading_frame rotated_frame hV hVhat
      (by intro j; fin_cases j; ext i; fin_cases i <;>
        norm_num [population, leading_frame, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.diagonal_apply])
      (by intro j; fin_cases j; ext i; fin_cases i <;>
        norm_num [rotated_population, rotated_frame, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two])
  have herr : ‖rotated_population - population‖ ≤ (4 / 5 : ℝ) := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    apply (Real.sqrt_le_iff).mpr
    norm_num [rotated_population, population, Fin.sum_univ_two, Real.norm_eq_abs,
      Real.rpow_two, sq_abs, Matrix.diagonal_apply]
  have hmin : min (√((1 : ℕ) : ℝ) *
      ‖(Matrix.toEuclideanLin (rotated_population - population)).toContinuousLinearMap‖)
      ‖rotated_population - population‖ ≤ (4 / 5 : ℝ) :=
    (min_le_right _ _).trans herr
  obtain ⟨O, hOm, hO⟩ := h.2.1
  refine ⟨?_, h.1.trans ?_, O, hOm, hO.trans ?_⟩
  · intro heq
    have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) heq
    norm_num [rotated_population, population] at hentry
  · nlinarith
  · have hc : 0 ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
    have hm := mul_le_mul_of_nonneg_left hmin hc
    linarith

example :
    ‖diagonal (fun j : Fin 1 => Real.sin (Real.arccos
      ((Matrix.toEuclideanLin (rotated_frameᵀ * leading_frame)).singularValues j.val)))‖ ≤
        (4 / 5 : ℝ) := proper_block_bounds.2.1

example :
    ∃ O : Matrix (Fin 1) (Fin 1) ℝ, O ∈ orthogonalGroup (Fin 1) ℝ ∧
      ‖rotated_frame * O - leading_frame‖ ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * (2 / 5) :=
  proper_block_bounds.2.2

private def left_population : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![5, 3, 1]
private noncomputable def left_rotated_population : Matrix (Fin 3) (Fin 3) ℝ :=
  !![3027 / 625, 336 / 625, 0; 336 / 625, 1973 / 625, 0; 0, 0, 1]
private def trailing_frame : Matrix (Fin 3) (Fin 2) ℝ := !![0, 0; 1, 0; 0, 1]
private noncomputable def rotated_trailing_frame : Matrix (Fin 3) (Fin 2) ℝ :=
  !![-7 / 25, 0; 24 / 25, 0; 0, 1]
private theorem three_dimensional_eigenvalues (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : M.IsHermitian) (hchar : M.charpoly = left_population.charpoly) :
    (isSymmetric_toEuclideanLin_iff.mpr hM).eigenvalues
      finrank_euclideanSpace_fin = ![5, 3, 1] := by
  rw [← List.ofFn_inj, ← LinearMap.IsSymmetric.sort_roots_charpoly_eq_eigenvalues]
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin, hchar]
  simp only [left_population, Matrix.charpoly_diagonal, Fin.prod_univ_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.prod_univ_zero, mul_one]
  rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero (5 : ℝ))
    (mul_ne_zero (Polynomial.X_sub_C_ne_zero (3 : ℝ)) (Polynomial.X_sub_C_ne_zero (1 : ℝ)))),
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero (3 : ℝ))
      (Polynomial.X_sub_C_ne_zero (1 : ℝ)))]
  simp only [Polynomial.roots_X_sub_C]
  norm_num [List.ofFn_succ]
  rw [Multiset.cons_swap]
  rw [Multiset.sort_cons (a := (5 : ℝ)) (s := 3 ::ₘ {1}) (r := (· ≥ ·)) (by norm_num)]
  rw [Multiset.sort_cons (a := (3 : ℝ)) (s := {1}) (r := (· ≥ ·)) (by norm_num)]
  simp
private theorem left_block_bounds :
    left_rotated_population ≠ left_population ∧
    ‖diagonal (fun j : Fin 2 => Real.sin (Real.arccos
      ((Matrix.toEuclideanLin (rotated_trailing_frameᵀ * trailing_frame)).singularValues j.val)))‖ ≤
        (4 / 5 : ℝ) ∧
    ∃ O : Matrix (Fin 2) (Fin 2) ℝ, O ∈ orthogonalGroup (Fin 2) ℝ ∧
      ‖rotated_trailing_frame * O - trailing_frame‖ ≤
        (2 : ℝ) ^ (3 / 2 : ℝ) * (2 / 5) := by
  have hS : left_population.IsHermitian := isHermitian_diagonal _
  have hShat : left_rotated_population.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [left_rotated_population]
  have hev := three_dimensional_eigenvalues left_population hS rfl
  let Q : Matrix (Fin 3) (Fin 3) ℝ :=
    !![24 / 25, -7 / 25, 0; 7 / 25, 24 / 25, 0; 0, 0, 1]
  have hQ : Qᵀ * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        Fin.sum_univ_succ]
  have hconj : left_rotated_population = Q * left_population * Qᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Q, left_rotated_population, left_population, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_succ]
  have hevhat := three_dimensional_eigenvalues left_rotated_population hShat (by
    calc
      left_rotated_population.charpoly = (Q * left_population * Qᵀ).charpoly :=
        congrArg Matrix.charpoly hconj
      _ = (Qᵀ * (Q * left_population)).charpoly := Matrix.charpoly_mul_comm _ _
      _ = left_population.charpoly := by rw [← Matrix.mul_assoc, hQ, Matrix.one_mul])
  have hV : trailing_frameᵀ * trailing_frame = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [trailing_frame, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.one_apply, Fin.sum_univ_succ]
  have hVhat : rotated_trailing_frameᵀ * rotated_trailing_frame = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [rotated_trailing_frame, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.one_apply, Fin.sum_univ_succ]
  have h :=
    MathlibExt.Analysis.DavisKahan.davis_kahan_sin_theta_population_gap
      left_population left_rotated_population hS hShat ![5, 3, 1] ![5, 3, 1]
      hev.symm hevhat.symm 2 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      2 (by norm_num) (by intro h; norm_num) (by intro h; omega)
      trailing_frame rotated_trailing_frame hV hVhat
      (by intro j; fin_cases j <;> ext i <;> fin_cases i <;>
        norm_num [left_population, trailing_frame, Matrix.mulVec, dotProduct,
          Fin.sum_univ_succ, Matrix.diagonal_apply])
      (by intro j; fin_cases j <;> ext i <;> fin_cases i <;>
        norm_num [left_rotated_population, rotated_trailing_frame, Matrix.mulVec,
          dotProduct, Fin.sum_univ_succ])
  have herr : ‖left_rotated_population - left_population‖ ≤ (4 / 5 : ℝ) := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    apply (Real.sqrt_le_iff).mpr
    norm_num [left_rotated_population, left_population, Fin.sum_univ_succ,
      Real.norm_eq_abs, Real.rpow_two, sq_abs, Matrix.diagonal_apply]
  have hmin : min (√((2 : ℕ) : ℝ) *
      ‖(Matrix.toEuclideanLin (left_rotated_population - left_population)).toContinuousLinearMap‖)
      ‖left_rotated_population - left_population‖ ≤ (4 / 5 : ℝ) :=
    (min_le_right _ _).trans herr
  obtain ⟨O, hOm, hO⟩ := h.2.1
  refine ⟨?_, h.1.trans ?_, O, hOm, hO.trans ?_⟩
  · intro heq
    have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) heq
    norm_num [left_rotated_population, left_population] at hentry
  · nlinarith
  · have hc : 0 ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
    have hm := mul_le_mul_of_nonneg_left hmin hc
    linarith

example :
    left_rotated_population ≠ left_population ∧
    ‖diagonal (fun j : Fin 2 => Real.sin (Real.arccos
      ((Matrix.toEuclideanLin (rotated_trailing_frameᵀ * trailing_frame)).singularValues j.val)))‖ ≤
        (4 / 5 : ℝ) ∧
    ∃ O : Matrix (Fin 2) (Fin 2) ℝ, O ∈ orthogonalGroup (Fin 2) ℝ ∧
      ‖rotated_trailing_frame * O - trailing_frame‖ ≤
        (2 : ℝ) ^ (3 / 2 : ℝ) * (2 / 5) := left_block_bounds

private def middle_frame : Matrix (Fin 3) (Fin 1) ℝ := !![0; 1; 0]
private noncomputable def rotated_middle_frame : Matrix (Fin 3) (Fin 1) ℝ :=
  !![-7 / 25; 24 / 25; 0]
private theorem interior_block_bounds :
    left_rotated_population ≠ left_population ∧
    ‖diagonal (fun j : Fin 1 => Real.sin (Real.arccos
      ((Matrix.toEuclideanLin (rotated_middle_frameᵀ * middle_frame)).singularValues j.val)))‖ ≤
        (4 / 5 : ℝ) ∧
    ∃ O : Matrix (Fin 1) (Fin 1) ℝ, O ∈ orthogonalGroup (Fin 1) ℝ ∧
      ‖rotated_middle_frame * O - middle_frame‖ ≤
        (2 : ℝ) ^ (3 / 2 : ℝ) * (2 / 5) := by
  have hS : left_population.IsHermitian := isHermitian_diagonal _
  have hShat : left_rotated_population.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [left_rotated_population]
  have hev := three_dimensional_eigenvalues left_population hS rfl
  let Q : Matrix (Fin 3) (Fin 3) ℝ :=
    !![24 / 25, -7 / 25, 0; 7 / 25, 24 / 25, 0; 0, 0, 1]
  have hQ : Qᵀ * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        Fin.sum_univ_succ]
  have hconj : left_rotated_population = Q * left_population * Qᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Q, left_rotated_population, left_population, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_succ]
  have hevhat := three_dimensional_eigenvalues left_rotated_population hShat (by
    calc
      left_rotated_population.charpoly = (Q * left_population * Qᵀ).charpoly :=
        congrArg Matrix.charpoly hconj
      _ = (Qᵀ * (Q * left_population)).charpoly := Matrix.charpoly_mul_comm _ _
      _ = left_population.charpoly := by rw [← Matrix.mul_assoc, hQ, Matrix.one_mul])
  have hV : middle_frameᵀ * middle_frame = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [middle_frame, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.one_apply, Fin.sum_univ_succ]
  have hVhat : rotated_middle_frameᵀ * rotated_middle_frame = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [rotated_middle_frame, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.one_apply, Fin.sum_univ_succ]
  -- The middle column `r = s = 2` of a three-dimensional population: both one-sided gaps
  -- `ev 0 - ev 1 = 2` and `ev 1 - ev 2 = 2` are hypotheses of the theorem here.
  have h :=
    MathlibExt.Analysis.DavisKahan.davis_kahan_sin_theta_population_gap
      left_population left_rotated_population hS hShat ![5, 3, 1] ![5, 3, 1]
      hev.symm hevhat.symm 2 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      2 (by norm_num) (by intro h; norm_num) (by intro h; norm_num)
      middle_frame rotated_middle_frame hV hVhat
      (by intro j; fin_cases j; ext i; fin_cases i <;>
        norm_num [left_population, middle_frame, Matrix.mulVec, dotProduct,
          Fin.sum_univ_succ, Matrix.diagonal_apply])
      (by intro j; fin_cases j; ext i; fin_cases i <;>
        norm_num [left_rotated_population, rotated_middle_frame, Matrix.mulVec,
          dotProduct, Fin.sum_univ_succ])
  have herr : ‖left_rotated_population - left_population‖ ≤ (4 / 5 : ℝ) := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    apply (Real.sqrt_le_iff).mpr
    norm_num [left_rotated_population, left_population, Fin.sum_univ_succ,
      Real.norm_eq_abs, Real.rpow_two, sq_abs, Matrix.diagonal_apply]
  have hmin : min (√((1 : ℕ) : ℝ) *
      ‖(Matrix.toEuclideanLin (left_rotated_population - left_population)).toContinuousLinearMap‖)
      ‖left_rotated_population - left_population‖ ≤ (4 / 5 : ℝ) :=
    (min_le_right _ _).trans herr
  obtain ⟨O, hOm, hO⟩ := h.2.1
  refine ⟨?_, h.1.trans ?_, O, hOm, hO.trans ?_⟩
  · intro heq
    have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) heq
    norm_num [left_rotated_population, left_population] at hentry
  · nlinarith
  · have hc : 0 ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
    have hm := mul_le_mul_of_nonneg_left hmin hc
    linarith

example :
    left_rotated_population ≠ left_population ∧
    ‖diagonal (fun j : Fin 1 => Real.sin (Real.arccos
      ((Matrix.toEuclideanLin (rotated_middle_frameᵀ * middle_frame)).singularValues j.val)))‖ ≤
        (4 / 5 : ℝ) ∧
    ∃ O : Matrix (Fin 1) (Fin 1) ℝ, O ∈ orthogonalGroup (Fin 1) ℝ ∧
      ‖rotated_middle_frame * O - middle_frame‖ ≤
        (2 : ℝ) ^ (3 / 2 : ℝ) * (2 / 5) := interior_block_bounds

end MathlibExtTest.Analysis.DavisKahan
