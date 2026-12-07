/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.Discriminant.RealRootedExtremal

/-! # Tests for pseudo-Jacobi discriminant extremizers -/

namespace Polynomial

private theorem pseudoJacobi_two_weightSum (l : ℝ) :
    pseudoJacobiWeightSum 2 l = 1 + 1 / (l - 1) := by
  norm_num [pseudoJacobiWeightSum, pseudoJacobiWeight, Finset.sum_range_succ, Finset.prod_range_succ]
  ring_nf

-- At d = 2 and λ = 2, both weights are one.
private theorem pseudoJacobi_two_weights_at_two :
    pseudoJacobiWeight 2 (2 : ℝ) 0 = 1 ∧ pseudoJacobiWeight 2 (2 : ℝ) 1 = 1 := by
  norm_num [pseudoJacobiWeight, Finset.prod_range_succ]

-- At the excluded lower endpoint m = a², no parameter in the allowed range gives the required value.
private theorem no_pseudoJacobi_parameter_at_lower_endpoint : ¬ ∃ l : ℝ, 2 ≤ l ∧ pseudoJacobiWeightSum 2 l = 1 := by
  rintro ⟨l, hl, hv⟩
  rw [pseudoJacobi_two_weightSum] at hv
  have hp : 0 < (1 : ℝ) / (l - 1) := div_pos one_pos (by linarith)
  linarith

private theorem pseudoJacobi_two_scaled : pseudoJacobi 2 (2 : ℝ) 2 = X ^ 2 - C 4 := by
  rw [← scaleRoots_pseudoJacobi]
  have h : pseudoJacobi 2 (1 : ℝ) 2 = X ^ 2 - C 1 := by
    norm_num [pseudoJacobi, pseudoJacobiWeight, Finset.sum_range_succ, Finset.prod_range_succ, sub_eq_add_neg]
  rw [h]
  ext n
  rw [coeff_scaleRoots]
  have hd : (X ^ 2 - C (1 : ℝ)).natDegree = 2 := by
    compute_degree
    norm_num
  rw [hd]
  rcases n with _ | _ | _ | n <;> norm_num [coeff_sub, coeff_X_pow, coeff_C, coeff_one]

-- The upper endpoint is attained by a concrete polynomial and equality determines it.
private theorem quadratic_max_discr_at_upper_endpoint :
    (X ^ 2 - C (4 : ℝ)).Monic ∧ (X ^ 2 - C (4 : ℝ)).natDegree = 2 ∧
    (X ^ 2 - C (4 : ℝ)).Splits ∧
    ‖(X ^ 2 - C (4 : ℝ)).eval₂ Complex.ofRealHom (2 * Complex.I)‖ = 8 ∧
    ∀ f : ℝ[X], f.Monic → f.natDegree = 2 → f.Splits →
      ‖f.eval₂ Complex.ofRealHom (2 * Complex.I)‖ = 8 →
        f.discr ≤ 16 ∧ (f.discr = 16 ↔ f = X ^ 2 - C 4) := by
  obtain ⟨l, _, _, huniq, hsplit, heval, hmax⟩ :=
    exists_pseudoJacobi_max_discr 2 (by decide) 2 8 (by norm_num) (by norm_num) (by norm_num)
  have hl : (2 : ℝ) = l := huniq 2 (by norm_num) (by rw [pseudoJacobi_two_weightSum]; norm_num)
  subst l
  have hdegree := natDegree_pseudoJacobi 2 (2 : ℝ) 2
  have hdisc : (pseudoJacobi 2 (2 : ℝ) 2).discr = 16 := by
    have hdeg : (pseudoJacobi 2 (2 : ℝ) 2).degree = 2 := by
      exact (degree_eq_iff_natDegree_eq_of_pos (by decide : 0 < (2 : ℕ))).2 hdegree
    have hc0 := coeff_pseudoJacobi 2 (2 : ℝ) 2 1 (by decide)
    have hc2 := coeff_pseudoJacobi 2 (2 : ℝ) 2 0 (by decide)
    have hc1 := coeff_pseudoJacobi_sub_one 2 (2 : ℝ) 2 (by decide)
    norm_num [pseudoJacobiWeight, Finset.prod_range_succ] at hc0 hc2 hc1
    rw [discr_of_degree_eq_two hdeg, hc0, hc1, hc2]
    norm_num
  have hmonic := monic_pseudoJacobi 2 (2 : ℝ) 2
  rw [hdisc, pseudoJacobi_two_scaled] at hmax
  rw [pseudoJacobi_two_scaled] at hmonic hdegree hsplit heval
  exact ⟨hmonic, hdegree, hsplit, heval, hmax⟩

-- A nonreal scale and an admissible integral parameter exercise the complex formula.
private theorem quadratic_discr_at_imaginary_scale : (pseudoJacobi 2 Complex.I (2 : ℂ)).discr = -4 := by
  rw [discr_pseudoJacobi 2 (by decide) Complex.I 2 (by
    intro j hj
    have : j = 1 := by simpa using hj
    subst j
    norm_num)]
  norm_num [pseudoJacobiDiscrFormula, Complex.I_sq, show Finset.Icc 1 2 = {1, 2} by decide,
    show Finset.Icc 1 1 = {1} by decide, show Finset.Icc 1 0 = ∅ by decide]

end Polynomial
