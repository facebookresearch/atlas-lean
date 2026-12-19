/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.DavenportMahler
import Mathlib.Tactic.NormNum

namespace DavenportMahlerTest
open Polynomial

-- An integral discriminant of absolute value at least one gives a nonzero quantitative
-- lower bound even when no root enumeration is available to the caller.
example (p : ℂ[X]) (hd : 2 ≤ p.natDegree) (disc : 1 ≤ ‖p.discr‖) {a b : ℂ}
    (ha : a ∈ p.roots) (hb : b ∈ p.roots) (ne : a ≠ b) :
    3 / ((p.natDegree : ℝ) ^ (p.natDegree + 2) * p.mahlerMeasure ^ (2 * (p.natDegree - 1))) ≤
      ‖a - b‖ ^ 2 := by
  have pd : 0 < p.natDegree := by omega
  have pm := mahlerMeasure_pos_of_ne_zero (ne_zero_of_natDegree_gt pd)
  have pos : 0 < (p.natDegree : ℝ) := by exact_mod_cast pd
  apply (div_le_iff₀ (mul_pos (pow_pos pos _) (pow_pos pm _))).mpr
  rw [mul_comm]; exact (by linarith : (3 : ℝ) ≤ 3 * ‖p.discr‖).trans
    (davenport_mahler_root_separation p hd ha hb ne)

-- The two roots have different sizes, and the polynomial is not monic. The Mahler measure
-- sees the exterior root and the leading coefficient, but not the interior root.
example : let p : ℂ[X] := C 2 * ((X - C 2) * (X - C (1 / 2)))
    p.mahlerMeasure = 4 ∧ p.discr = 9 ∧
      3 * ‖p.discr‖ ≤ (2 : ℝ) ^ 4 * p.mahlerMeasure ^ 2 * ‖(2 : ℂ) - 1 / 2‖ ^ 2 := by
  let p : ℂ[X] := C 2 * ((X - C 2) * (X - C (1 / 2)))
  have deg : p.natDegree = 2 := by
    simp [p, natDegree_C_mul (by norm_num : (2 : ℂ) ≠ 0), natDegree_mul (X_sub_C_ne_zero _)
      (X_sub_C_ne_zero _)]
  have roots : p.roots = {2, 1 / 2} := by
    rw [show p.roots = ((X - C 2) * (X - C (1 / 2)) : ℂ[X]).roots from roots_C_mul _ (by norm_num),
      roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C, roots_X_sub_C]
    rfl
  change p.mahlerMeasure = 4 ∧ p.discr = 9 ∧ _
  refine ⟨?_, ?_, ?_⟩
  · rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, roots]
    have lc : p.leadingCoeff = 2 := by simp [p, leadingCoeff_mul]
    rw [lc]; norm_num [norm_div]
  · rw [discr_of_degree_eq_two ((degree_eq_iff_natDegree_eq_of_pos (by decide : 0 < 2)).mpr deg)]
    have exp : p = C 2 * X ^ 2 - C 5 * X + C 2 := by
      apply Polynomial.funext; intro x; simp [p]; ring
    rw [exp]; norm_num [coeff_sub, coeff_X_pow]
  · change 3 * ‖p.discr‖ ≤ (2 : ℝ) ^ 4 * p.mahlerMeasure ^ 2 * ‖(2 : ℂ) - 1 / 2‖ ^ 2
    simpa [deg] using davenport_mahler_root_separation p (by omega)
      (a := 2) (b := 1 / 2) (by simp [roots]) (by simp [roots]) (by norm_num)

end DavenportMahlerTest
