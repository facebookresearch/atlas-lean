/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.RayleighResidualGap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the Rayleigh quotient residual bound

With eigenvalues `-1` and `24` and squared coordinate norms `9/25` and `16/25`,
the Rayleigh quotient is `15` and the squared residual is `144`. These values
are computed independently of the bound.
-/

open scoped InnerProductSpace
open Matrix Module.End WithLp
open MathlibExt.Analysis.InnerProductSpace.CourantFischer

namespace RayleighResidualGapTests

private noncomputable def A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![-1, 24]

private noncomputable def u : EuclideanSpace ℂ (Fin 2) := toLp 2 ![3 / 5, (4 / 5) * Complex.I]

private lemma hA : A.IsHermitian := by
  rw [A, isHermitian_diagonal_iff]
  intro i
  fin_cases i <;> simp [IsSelfAdjoint, star_neg]

private lemma hu : ‖u‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
  norm_num [u, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im]

private lemma Au : A.toEuclideanLin u = toLp 2 ![-(3 / 5), (96 / 5) * Complex.I] := by
  ext i
  change (A *ᵥ ofLp u) i = _
  rw [A, mulVec_diagonal]
  fin_cases i <;> simp [u]
  ring

private lemma quotient : rayleighForm A.toEuclideanLin u = 15 := by
  have hT : A.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA
  have h := congrArg Complex.re (inner_self_apply_eq_expansion hT finrank_euclideanSpace u)
  rw [show ∀ x : ℝ, Complex.re (RCLike.ofReal x : ℂ) = x from Complex.ofReal_re,
    ← rayleighForm_eq_expansion hT finrank_euclideanSpace] at h
  rw [← h, Au, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  norm_num [u, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]

private lemma residual : ‖A.toEuclideanLin u - (15 : ℂ) • u‖ ^ 2 = 144 := by
  rw [Au, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  norm_num [u, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]

private lemma eigenvalue_iff (t : ℝ) :
    HasEigenvalue A.toEuclideanLin (t : ℂ) ↔ t = -1 ∨ t = 24 := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum]
  change (t : ℂ) ∈ spectrum ℂ (A.toLpLin 2 2) ↔ _
  rw [spectrum_toLpLin, A, spectrum_diagonal, Set.mem_range]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · left
      exact Complex.ofReal_injective (by simpa using hi.symm)
    · right
      exact Complex.ofReal_injective (by simpa using hi.symm)
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

private lemma gap : ∀ t ∈ Set.Ioo (-1 : ℝ) 24, ¬ HasEigenvalue A.toEuclideanLin (t : ℂ) := by
  intro t ht he
  rcases (eigenvalue_iff t).mp he with rfl | rfl
  · exact (lt_irrefl _ ht.1)
  · exact (lt_irrefl _ ht.2)

-- Both endpoints are eigenvalues, and with the open gap the bound is attained.
example : HasEigenvalue A.toEuclideanLin (-1 : ℂ) ∧
    HasEigenvalue A.toEuclideanLin (24 : ℂ) ∧
    (24 - rayleighForm A.toEuclideanLin u) * (rayleighForm A.toEuclideanLin u - (-1)) =
      ‖A.toEuclideanLin u - (rayleighForm A.toEuclideanLin u : ℂ) • u‖ ^ 2 := by
  constructor
  · simpa using (eigenvalue_iff (-1)).mpr (Or.inl rfl)
  constructor
  · simpa using (eigenvalue_iff 24).mpr (Or.inr rfl)
  · rw [quotient]
    simp only [Complex.ofReal_ofNat, residual]
    norm_num

-- Narrowing the gap gives a strict bound; widening past `24` falsifies the inequality.
example : (23 - (15 : ℝ)) * (15 - (-1)) < ‖A.toEuclideanLin u - (15 : ℂ) • u‖ ^ 2 ∧
    ‖A.toEuclideanLin u - (15 : ℂ) • u‖ ^ 2 < (25 - (15 : ℝ)) * (15 - (-1)) := by
  rw [residual]
  norm_num

-- Client of the public theorem using the independently established hypotheses.
example : (24 - (15 : ℝ)) * (15 - (-1)) ≤ ‖A.toEuclideanLin u - (15 : ℂ) • u‖ ^ 2 := by
  have hρ : rayleighForm A.toEuclideanLin u ∈ Set.Ioo (-1 : ℝ) 24 := by
    rw [quotient]
    norm_num [Set.mem_Ioo]
  have h := hA.rayleigh_residual_gap u hu (-1) 24 hρ gap
  simpa only [quotient, Complex.ofReal_ofNat] using h

end RayleighResidualGapTests
