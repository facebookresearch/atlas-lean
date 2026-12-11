/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ExactSampling
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Tests for stability preserved by exact sampling

These tests cover a real two-by-two diagonal matrix with distinct negative eigenvalues
(both directions of the equivalence, each with an independent direct proof), a complex
scalar matrix with nonzero imaginary part, and the contrapositive on a strictly
unstable real scalar matrix.

Source: E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional
Systems*, 2nd ed., Texts in Applied Mathematics 6, Springer, 1998, Appendix A.3,
Lemma/Exercise A.3.2 and its spectral-mapping consequence (pp. 453-454), Section 3.4,
proof of Theorem 4 (p. 102), and Appendix C.5, Proposition C.5.1 (pp. 491-492).
-/

namespace MathlibExtTest.Analysis.ExactSampling

open scoped Matrix

private def realA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(-1), (-2)]

private theorem phi_ofReal (x : ℝ) : RCLike.map ℝ ℂ x = Complex.ofReal x := by
  simp [RCLike.map_from_real]

private theorem realA_mem_spectrum (μ : ℂ)
    (hμ : μ ∈ spectrum ℂ (realA.map (RCLike.map ℝ ℂ))) :
    μ = Complex.ofReal (-1) ∨ μ = Complex.ofReal (-2) := by
  simp only [realA, Matrix.diagonal_map (map_zero _), spectrum_diagonal,
    Set.mem_range, Fin.exists_fin_two] at hμ
  rcases hμ with hμ | hμ
  · left
    simpa [phi_ofReal, Matrix.cons_val_zero, Matrix.cons_val_one] using hμ.symm
  · right
    simpa [phi_ofReal, Matrix.cons_val_zero, Matrix.cons_val_one] using hμ.symm

private theorem realA_hurwitz : realA.IsHurwitzRCLike := by
  intro μ hμ
  rcases realA_mem_spectrum μ hμ with rfl | rfl
  · rw [Complex.ofReal_re]
    norm_num
  · rw [Complex.ofReal_re]
    norm_num

/-- A Hurwitz real two-by-two matrix has convergent exact samples. -/
example : (NormedSpace.exp ((1 : ℝ) • realA)).IsConvergentRCLike :=
  (WantedExt.Analysis.ExactSamplingWanted.isHurwitz_iff_isConvergent_exp realA 1
    one_pos).mp realA_hurwitz

private theorem realA_convergent :
    (NormedSpace.exp ((1 : ℝ) • realA)).IsConvergentRCLike := by
  intro μ hμ
  simp only [one_smul, realA, Matrix.exp_diagonal, Matrix.diagonal_map (map_zero _),
    spectrum_diagonal, Set.mem_range, Fin.exists_fin_two] at hμ
  rcases hμ with hμ | hμ
  · have hnorm : ‖Complex.ofReal (Real.exp (![-1, -2] 0))‖
        = |Real.exp (![-1, -2] 0)| := RCLike.norm_ofReal _
    rw [← hμ, phi_ofReal, Pi.coe_exp, ← Real.exp_eq_exp_ℝ, hnorm,
      abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    norm_num [Matrix.cons_val_zero]
  · have hnorm : ‖Complex.ofReal (Real.exp (![-1, -2] 1))‖
        = |Real.exp (![-1, -2] 1)| := RCLike.norm_ofReal _
    rw [← hμ, phi_ofReal, Pi.coe_exp, ← Real.exp_eq_exp_ℝ, hnorm,
      abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- A convergent exact sample comes from a Hurwitz matrix. -/
example : realA.IsHurwitzRCLike :=
  (WantedExt.Analysis.ExactSamplingWanted.isHurwitz_iff_isConvergent_exp realA 1
    one_pos).mpr realA_convergent

private def complexA : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.diagonal ![(-1 + 2 * Complex.I)]

private theorem complexA_hurwitz : complexA.IsHurwitzRCLike := by
  have hid : ∀ z : ℂ, RCLike.map ℂ ℂ z = z := fun z => by
    rw [RCLike.map_same_eq_id]
    rfl
  intro μ hμ
  simp only [complexA, Matrix.diagonal_map (map_zero _), spectrum_diagonal,
    Set.mem_range] at hμ
  obtain ⟨i, hi⟩ := hμ
  rw [hid] at hi
  have hi0 : i = 0 := Subsingleton.elim _ _
  subst hi0
  rw [← hi]
  simp

/-- A Hurwitz complex scalar matrix with imaginary part has convergent samples. -/
example : (NormedSpace.exp ((1 : ℝ) • complexA)).IsConvergentRCLike :=
  (WantedExt.Analysis.ExactSamplingWanted.isHurwitz_iff_isConvergent_exp complexA 1
    one_pos).mp complexA_hurwitz

private def unstableA : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![(1)]

private theorem unstableA_not_hurwitz : ¬ unstableA.IsHurwitzRCLike := by
  intro hH
  have hmem : Complex.ofReal (1 : ℝ)
      ∈ spectrum ℂ (unstableA.map (RCLike.map ℝ ℂ)) := by
    simp only [unstableA, Matrix.diagonal_map (map_zero _), spectrum_diagonal,
      Set.mem_range]
    exact ⟨0, by simp⟩
  have hlt := hH _ hmem
  norm_num at hlt

/-- A strictly unstable matrix does not have convergent exact samples. -/
example : ¬ (NormedSpace.exp ((1 : ℝ) • unstableA)).IsConvergentRCLike :=
  mt (WantedExt.Analysis.ExactSamplingWanted.isHurwitz_iff_isConvergent_exp unstableA 1
    one_pos).mpr unstableA_not_hurwitz

end MathlibExtTest.Analysis.ExactSampling
