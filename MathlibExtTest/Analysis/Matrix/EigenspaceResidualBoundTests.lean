/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.EigenspaceResidualBound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Regression tests for the residual bound on the angle to an eigenspace

Diagonal matrices let us compute the spectrum, whole-eigenspace projections, Rayleigh
quotient, and residual directly. None of these computations uses the theorem under test.
-/

open scoped BigOperators InnerProductSpace
open Matrix Module.End WithLp

namespace EigenspaceResidualBoundTests

noncomputable section

private def diag {n : ℕ} (d : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal fun i ↦ (d i : ℂ)

private lemma diagHermitian {n : ℕ} (d : Fin n → ℝ) : (diag d).IsHermitian := by
  rw [diag, isHermitian_diagonal_iff]
  intro i
  exact Complex.conj_ofReal _

private lemma diagApply {n : ℕ} (d : Fin n → ℝ) (x : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    ((diag d).toEuclideanLin x) i = (d i : ℂ) * x i :=
  Matrix.mulVec_diagonal (fun j ↦ (d j : ℂ)) (ofLp x) i

private lemma diagVec {n : ℕ} (d : Fin n → ℝ) (x : EuclideanSpace ℂ (Fin n)) :
    (diag d).toEuclideanLin x = toLp 2 fun i ↦ (d i : ℂ) * x i := by
  ext i
  exact diagApply d x i

private lemma diagSpectrum {n : ℕ} (d : Fin n → ℝ) :
    Finset.univ.image (diagHermitian d).eigenvalues = Finset.univ.image d := by
  ext μ
  simp only [Finset.mem_image, Finset.mem_univ, true_and, ← Set.mem_range]
  rw [← (diagHermitian d).spectrum_real_eq_range_eigenvalues, ← spectrum.algebraMap_mem_iff ℂ]
  simp [diag, spectrum_diagonal]

private lemma diagProj {n : ℕ} (d : Fin n → ℝ) (μ : ℝ) (x : EuclideanSpace ℂ (Fin n)) :
    (eigenspace (diag d).toEuclideanLin (μ : ℂ)).starProjection x =
      toLp 2 fun i ↦ if d i = μ then x i else 0 := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · rw [mem_eigenspace_iff, diagVec]
    ext i
    by_cases h : d i = μ <;> simp [h]
  · rw [Submodule.mem_orthogonal]
    intro y hy
    rw [mem_eigenspace_iff] at hy
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : d i = μ
    · simp [h]
    · have he : (d i : ℂ) * y i = (μ : ℂ) * y i := by
        simpa only [diagApply, PiLp.smul_apply, smul_eq_mul] using
          congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ v i) hy
      have hz : y i = 0 := by
        refine (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr (Complex.ofReal_injective.ne h))
        rw [sub_mul, he, sub_self]
      simp [hz]

private def d : Fin 3 → ℝ := ![0, 0, 9]

private def x : EuclideanSpace ℂ (Fin 3) := toLp 2 ![1 / 3, 2 / 3, 2 / 3]

private lemma xNorm : ‖x‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
  norm_num [x, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.div_re, Complex.div_im, Complex.normSq_ofNat]

private lemma spectrumD : Finset.univ.image (diagHermitian d).eigenvalues = {0, 9} := by
  rw [diagSpectrum]
  norm_num [d, Fin.univ_succ]

-- Both coordinates in the repeated zero eigenspace survive; only the last is removed.
private lemma projectX0 : (eigenspace (diag d).toEuclideanLin (0 : ℂ)).starProjection x =
    toLp 2 ![1 / 3, 2 / 3, 0] := by
  rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, diagProj]
  ext i
  fin_cases i <;> norm_num [d, x]

private lemma projectX9 : (eigenspace (diag d).toEuclideanLin (9 : ℂ)).starProjection x =
    toLp 2 ![0, 0, 2 / 3] := by
  rw [show (9 : ℂ) = ((9 : ℝ) : ℂ) by norm_num, diagProj]
  ext i
  fin_cases i <;> norm_num [d, x]

example : Complex.re ⟪(diag d).toEuclideanLin x, x⟫_ℂ = 4 := by
  rw [diagVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  norm_num [Fin.sum_univ_succ, d, x, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.div_re, Complex.div_im, Complex.normSq_ofNat]

private lemma residualXSq : ‖(diag d).toEuclideanLin x - (4 : ℂ) • x‖ ^ 2 = 20 := by
  rw [diagVec]
  norm_num [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, d, x, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.div_re, Complex.div_im, Complex.normSq_ofNat]

-- The two spectral contributions are 16·5/9 and 25·4/9, with sum 20.
example : (∑ μ ∈ Finset.univ.image (diagHermitian d).eigenvalues,
    |μ - 4| ^ 2 * ‖(eigenspace (diag d).toEuclideanLin (μ : ℂ)).starProjection x‖ ^ 2) = 20 := by
  rw [spectrumD, Finset.sum_insert (by norm_num), Finset.sum_singleton,
    Complex.ofReal_zero, projectX0, show ((9 : ℝ) : ℂ) = 9 by norm_num, projectX9]
  norm_num [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.div_re, Complex.div_im, Complex.normSq_ofNat]

private lemma sineXSq :
    ‖x - (eigenspace (diag d).toEuclideanLin (0 : ℂ)).starProjection x‖ ^ 2 = 4 / 9 := by
  rw [projectX0]
  norm_num [x, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.div_re, Complex.div_im,
    Complex.normSq_ofNat]

-- The minimum excludes the distinct value 0, not just one copy of it; it is 5, not 4.
example : ∃ h : ((Finset.univ.image (diagHermitian d).eigenvalues).erase 0).Nonempty,
    (((Finset.univ.image (diagHermitian d).eigenvalues).erase 0).image
      (fun μ ↦ |μ - 4|)).min' (h.image _) = 5 := by
  simp [spectrumD]
  norm_num

example : (5 : ℝ) ^ 2 * ‖x - (eigenspace (diag d).toEuclideanLin (0 : ℂ)).starProjection x‖ ^ 2
    ≤ ‖(diag d).toEuclideanLin x - (4 : ℂ) • x‖ ^ 2 := by
  rw [sineXSq, residualXSq]
  norm_num

-- Scalar matrix: the complementary spectrum is empty, and the eigenspace is all of ℂ².
example : (Finset.univ.image (diagHermitian (fun _ : Fin 2 ↦ 7)).eigenvalues).erase 7 = ∅ ∧
    eigenspace (diag (fun _ : Fin 2 ↦ 7)).toEuclideanLin (7 : ℂ) = ⊤ := by
  constructor
  · rw [diagSpectrum]
    simp [Fin.univ_succ]
  · apply top_unique
    intro y _
    rw [mem_eigenspace_iff, diagVec]
    ext i
    simp

-- For an exact eigenvector, both the residual and the sine of the angle are zero.
example : let v : EuclideanSpace ℂ (Fin 3) := toLp 2 ![1, 0, 0]
    (diag d).toEuclideanLin v = 0 ∧
      (eigenspace (diag d).toEuclideanLin (0 : ℂ)).starProjection v = v := by
  intro v
  have hv : (diag d).toEuclideanLin v = 0 := by
    rw [diagVec]
    ext i
    fin_cases i <;> norm_num [v, d]
  exact ⟨hv, Submodule.starProjection_eq_self_iff.mpr (by simp [hv])⟩

-- Both 0 and 2 are closest: the Rayleigh quotient is 1. The residual has four
-- coordinates of magnitude 1/2; the part outside either eigenspace has two.
open MathlibExt.Analysis.InnerProductSpace.CourantFischer in
example : let a : Fin 4 → ℝ := ![0, 0, 2, 2]
    let y : EuclideanSpace ℂ (Fin 4) := toLp 2 ![1 / 2, 1 / 2, 1 / 2, 1 / 2]
    let T := (diag a).toEuclideanLin
    let S := Finset.univ.image (diagHermitian a).eigenvalues
    let ρ := rayleighForm T y
    let r := T y - (ρ : ℂ) • y
    let Q := fun μ : ℝ ↦ (eigenspace T (μ : ℂ)).starProjection
    S = {0, 2} ∧ ρ = 1 ∧ ‖r‖ ^ 2 = 1 ∧
      ∀ lam ∈ ({0, 2} : Finset ℝ), ∃ hne : (S.erase lam).Nonempty,
        let δ := ((S.erase lam).image (fun μ ↦ |μ - ρ|)).min' (hne.image _)
        δ = 1 ∧ ‖y - Q lam y‖ ^ 2 = 1 / 2 ∧
          δ ^ 2 * ‖y - Q lam y‖ ^ 2 ≤ ‖r‖ ^ 2 ∧ ‖y - Q lam y‖ ≤ ‖r‖ / δ := by
  intro a y T S ρ r Q
  have hS : S = {0, 2} := by
    dsimp only [S]
    rw [diagSpectrum]
    norm_num [a, Fin.univ_succ]
  have hy : ‖y‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    norm_num [y, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.div_re, Complex.div_im, Complex.normSq_ofNat]
  have hinner : Complex.re ⟪y, T y⟫_ℂ = 1 := by
    dsimp only [T]
    rw [diagVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    norm_num [a, y, Fin.sum_univ_succ, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.div_re, Complex.div_im, Complex.normSq_ofNat]
  have hT : T.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr (diagHermitian a)
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  have hρ : ρ = 1 := by
    change rayleighForm T y = 1
    rw [rayleighForm_eq_expansion hT hdim, ← hinner, inner_self_apply_eq_expansion hT hdim]
    exact (Complex.ofReal_re _).symm
  have hr : ‖r‖ ^ 2 = 1 := by
    dsimp only [r]
    rw [hρ]
    dsimp only [T]
    rw [diagVec]
    norm_num [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, a, y, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_ofNat]
  refine ⟨hS, hρ, hr, fun lam hlam ↦ ?_⟩
  have hcases : lam = 0 ∨ lam = 2 := by simpa using hlam
  have hdist (μ : ℝ) (hμ : μ ∈ ({0, 2} : Finset ℝ)) : |μ - ρ| = 1 := by
    have hm : μ = 0 ∨ μ = 2 := by simpa using hμ
    rcases hm with rfl | rfl <;> norm_num [hρ]
  have hclosest (μ : ℝ) (hμ : μ ∈ S) : |lam - ρ| ≤ |μ - ρ| := by
    rw [hdist lam hlam, hdist μ (hS ▸ hμ)]
  have herase : S.erase lam = {2 - lam} := by
    rw [hS]
    rcases hcases with rfl | rfl
    · norm_num
    · rw [Finset.pair_comm (0 : ℝ) 2]
      norm_num
  have hne : (S.erase lam).Nonempty := by rw [herase]; exact Finset.singleton_nonempty _
  refine ⟨hne, ?_⟩
  intro δ
  have hgapSet : (S.erase lam).image (fun μ ↦ |μ - ρ|) = {1} := by
    rw [herase]
    rcases hcases with rfl | rfl <;> norm_num [hρ]
  have hgap : δ = 1 := Finset.mem_singleton.mp (hgapSet ▸ Finset.min'_mem _ _)
  have hoff : ‖y - Q lam y‖ ^ 2 = 1 / 2 := by
    dsimp only [Q, T]
    rw [diagProj]
    rcases hcases with rfl | rfl <;>
      norm_num [a, y, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.div_re, Complex.div_im,
        Complex.normSq_ofNat]
  have hpos : 0 < δ := hgap.symm ▸ zero_lt_one
  have hmem : lam ∈ S := hS.symm ▸ hlam
  have hbound := ((diagHermitian a).residual_bound_eigenspace y hy).2
  rcases hcases with rfl | rfl
  · exact ⟨hgap, hoff, (hbound 0 hmem hclosest).2.1 hne hpos⟩
  · exact ⟨hgap, hoff, (hbound 2 hmem hclosest).2.1 hne hpos⟩

-- The simple eigenspace at 9 is the last coordinate. The phase `I` on its unit
-- eigenvector does not change the acute angle: both sine formulas give 3/5.
example : let y : EuclideanSpace ℂ (Fin 3) := toLp 2 ![0, 3 / 5, 4 / 5]
    let v : EuclideanSpace ℂ (Fin 3) := toLp 2 ![0, 0, Complex.I]
    ‖y - (eigenspace (diag d).toEuclideanLin (9 : ℂ)).starProjection y‖ = 3 / 5 ∧
      Real.sin (Real.arccos ‖⟪v, y⟫_ℂ‖) = 3 / 5 := by
  intro y v
  have hp : (eigenspace (diag d).toEuclideanLin (9 : ℂ)).starProjection y =
      toLp 2 ![0, 0, 4 / 5] := by
    rw [show (9 : ℂ) = ((9 : ℝ) : ℂ) by norm_num, diagProj]
    ext i
    fin_cases i <;> norm_num [d, y]
  constructor
  · rw [hp]
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    norm_num [y, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.div_re, Complex.div_im,
      Complex.normSq_ofNat]
  · rw [Real.sin_arccos, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [← Real.sqrt_sq (show 0 ≤ (3 / 5 : ℝ) by norm_num)]
    congr 1
    norm_num [v, y, Fin.sum_univ_succ, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq_ofNat]

-- Public client: request the complete spectral expansion at the mixed unit vector.
example :
    let T := (diag d).toEuclideanLin
    let ρ := MathlibExt.Analysis.InnerProductSpace.CourantFischer.rayleighForm T x
    ‖T x - (ρ : ℂ) • x‖ ^ 2 = ∑ μ ∈ Finset.univ.image (diagHermitian d).eigenvalues,
      |μ - ρ| ^ 2 * ‖(eigenspace T (μ : ℂ)).starProjection x‖ ^ 2 :=
  ((diagHermitian d).residual_bound_eigenspace x xNorm).1

end

end EigenspaceResidualBoundTests
