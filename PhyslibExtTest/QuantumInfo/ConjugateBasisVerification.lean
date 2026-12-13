/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.ConjugateBasisVerification

noncomputable section
open Matrix Complex PhyslibExt.QuantumInfo.ConjugateBasisVerification
namespace PhyslibExtTest.QuantumInfo.ConjugateBasisVerification

-- A common phase (1+i)/√2 on both columns avoids square roots in the Pauli tests.
private abbrev w : ℂ := ⟨1 / 2, 1 / 2⟩
private def xBasis : unitaryGroup (Fin 2) ℂ :=
  ⟨!![w, w; w, -w], by
    apply mem_unitaryGroup_iff.mpr
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [w, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, RCLike.star_def,
        Matrix.one_apply, Complex.mul_re, Complex.mul_im]⟩
private def yBasis : unitaryGroup (Fin 2) ℂ :=
  ⟨!![w, w; I * w, -(I * w)], by
    apply mem_unitaryGroup_iff.mpr
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [w, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, RCLike.star_def,
        Matrix.one_apply, Complex.mul_re, Complex.mul_im]⟩
private def pauli : Fin 3 → unitaryGroup (Fin 2) ℂ := ![1, xBasis, yBasis]

-- Three equally likely Pauli measurements attain the sharp bound for a Bell pair.
-- Zhu and Hayashi give these tests in (49), p. 6, crediting [8] (as attributed, not read).
example : worstPass pauli ProbDistribution.uniform = 1 / 3 := by
  apply (verification_bound (n := Fin 2) (by decide) pauli ProbDistribution.uniform).2.mpr
  refine ⟨fun _ ↦ rfl, ?_⟩
  intro i j ne a b; fin_cases i <;> fin_cases j <;> try exact (ne rfl).elim
  all_goals fin_cases a <;> fin_cases b <;>
    norm_num [pauli, xBasis, yBasis, w, Complex.normSq_apply, Matrix.mul_apply,
      Fin.sum_univ_two, conjTranspose_apply, RCLike.star_def, Matrix.one_apply,
      Complex.mul_re, Complex.mul_im]

-- This second basis is distinct from the first and has squared overlap 9/25, not 1/2.
private def tilted : unitaryGroup (Fin 2) ℂ :=
  ⟨!![3 / 5, -(4 / 5); 4 / 5, 3 / 5], by
    apply mem_unitaryGroup_iff.mpr
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, RCLike.star_def,
        Matrix.one_apply, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
        Complex.normSq_apply]⟩
private def biased : Fin 2 → unitaryGroup (Fin 2) ℂ := ![1, tilted]
example : (1 / 2 : ℝ) < worstPass biased ProbDistribution.uniform := by
  obtain ⟨lo, eq⟩ := verification_bound (n := Fin 2) (by decide) biased ProbDistribution.uniform
  apply lt_of_le_of_ne lo
  intro h
  have z := (eq.mp h.symm).2 0 1 (by decide) 0 0
  norm_num [biased, tilted, Complex.normSq_apply, Matrix.mul_apply, Fin.sum_univ_two,
    conjTranspose_apply, RCLike.star_def, Matrix.one_apply, Complex.mul_re, Complex.mul_im,
    Complex.div_re, Complex.div_im] at z

-- Even mutually unbiased bases cannot saturate the bound if one setting has zero weight.
example : (1 / 2 : ℝ) < worstPass (![1, xBasis] : Fin 2 → _) (ProbDistribution.constant 0) := by
  obtain ⟨lo, eq⟩ := verification_bound (n := Fin 2) (by decide)
    (![1, xBasis] : Fin 2 → _) (ProbDistribution.constant 0)
  apply lt_of_le_of_ne lo; intro h
  have z := (eq.mp h.symm).1 1
  norm_num [ProbDistribution.constant_eq] at z

end PhyslibExtTest.QuantumInfo.ConjugateBasisVerification
