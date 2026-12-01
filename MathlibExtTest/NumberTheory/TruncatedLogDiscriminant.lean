/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormDet
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.NumberTheory.TruncatedLogResultantPos

open MetaMathlibExt Polynomial

example : truncatedLogPolynomial 0 = 1 := by
  ext j
  by_cases hj : j = 0 <;> simp [coeff_truncatedLogPolynomial, coeff_one, hj]

example : ¬ IsSquare (truncatedLogPolynomial 6).discr :=
  not_isSquare_discr_truncatedLog_three_five_seven_mul (q := 2) (hq := by decide)
    (hn := Or.inl rfl)

example : ¬ IsSquare (truncatedLogPolynomial 25).discr :=
  not_isSquare_discr_truncatedLog_three_five_seven_mul (q := 5) (hq := by decide)
    (hn := Or.inr (Or.inl rfl))

example : ¬ IsSquare (truncatedLogPolynomial 15005).discr :=
  not_isSquare_discr_truncatedLog_three_five_seven_mul (q := 3001) (hq := by norm_num)
    (hn := Or.inr (Or.inl rfl))

example : ¬ IsSquare (truncatedLogPolynomial 77).discr :=
  not_isSquare_discr_truncatedLog_three_five_seven_mul (q := 11) (hq := by decide)
    (hn := Or.inr (Or.inr rfl))

-- The coefficients of F₂ are 1, 1, and 1/2, giving the discriminant 1 - 2 = -1.
example : (truncatedLogPolynomial 2).discr = -1 := by
  have hdeg : (truncatedLogPolynomial 2).natDegree = 2 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      rw [coeff_truncatedLogPolynomial, ite_eq_right (by omega), ite_eq_right hj.not_ge]
    · norm_num [coeff_truncatedLogPolynomial]
  rw [discr_of_degree_eq_two ((degree_eq_iff_natDegree_eq_of_pos (by decide)).mpr hdeg)]
  norm_num [coeff_truncatedLogPolynomial]

-- Form the Sylvester matrix directly from the coefficients and evaluate its determinant.
private lemma discr_truncatedLogPolynomial_four : (truncatedLogPolynomial 4).discr = 725 / 432 := by
  let f := truncatedLogPolynomial 4
  have hdeg : f.natDegree = 4 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      rw [show f = truncatedLogPolynomial 4 by rfl, coeff_truncatedLogPolynomial,
        ite_eq_right (by omega), ite_eq_right hj.not_ge]
    · norm_num [f, coeff_truncatedLogPolynomial]
  let e : Fin (f.natDegree - 1 + f.natDegree) ≃ Fin 7 := finCongr (by omega)
  have hmatrix : f.sylvesterDeriv.reindex e e =
      !![    1,     0,     0, 1, 0, 0, 0;
             1,     1,     0, 1, 1, 0, 0;
         1 / 2,     1,     1, 1, 1, 1, 0;
         1 / 3, 1 / 2,     1, 1, 1, 1, 1;
         1 / 4, 1 / 3, 1 / 2, 0, 1, 1, 1;
             0, 1 / 4, 1 / 3, 0, 0, 1, 1;
             0,     0,     1, 0, 0, 0, 4] := by
    ext i j
    simp [e, sylvesterDeriv, sylvester, hdeg, Fin.addCases, Matrix.updateRow_apply,
      Matrix.of_apply, Fin.ext_iff, Fin.val_fin_le, Set.mem_Icc,
      coeff_derivative, f, coeff_truncatedLogPolynomial]
    fin_cases i <;> fin_cases j <;> norm_num [Fin.ext_iff]
  change f.discr = _
  rw [discr, ← Matrix.det_reindex_self e, hmatrix, hdeg]
  eval_det
  norm_num

example : ¬ IsSquare (truncatedLogPolynomial 4).discr := by
  rw [discr_truncatedLogPolynomial_four]
  norm_num

-- The public theorem also handles positive even degrees with positive discriminant.
example : ¬ IsSquare (truncatedLogPolynomial 4).discr :=
  not_isSquare_discr_truncatedLog_of_mod_four (by decide) (Or.inl rfl)
