/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.Goncalves
import Mathlib.Tactic.NormNum

namespace GoncalvesTest
open Polynomial Finset

-- One root inside and one outside: Landau gives 4, whereas Gonçalves gives 17/4.
-- The coefficient energy is 33/4, so the refined inequality can itself be strict.
example : let p : ℂ[X] := (X - C 2) * (X - C (1 / 2))
    17 / 4 ≤ ∑ k ∈ p.support, ‖p.coeff k‖ ^ 2 ∧
      (∑ k ∈ p.support, ‖p.coeff k‖ ^ 2) = 33 / 4 := by
  let p : ℂ[X] := (X - C 2) * (X - C (1 / 2))
  have deg : p.natDegree = 2 := by
    simp [p, natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)]
  have measure : p.mahlerMeasure = 2 := by norm_num [p, mahlerMeasure_mul, norm_div]
  have lc : p.leadingCoeff = 1 := ((monic_X_sub_C _).mul (monic_X_sub_C _)).leadingCoeff
  have bot : p.coeff 0 = 1 := by norm_num [p, mul_coeff_zero]
  change 17 / 4 ≤ ∑ k ∈ p.support, ‖p.coeff k‖ ^ 2 ∧ _
  constructor
  · have bound := goncalves_mahlerMeasure p (by omega)
    rw [measure, lc, bot] at bound; norm_num at bound; exact bound
  · have exp : p = X ^ 2 - C (5 / 2) * X + 1 := by
      apply Polynomial.funext; intro z; simp [p]; ring
    change p.sum (fun _ a ↦ ‖a‖ ^ 2) = _; rw [sum_over_range _ (by simp), deg, exp]
    norm_num [sum_range_succ, coeff_sub, coeff_X_pow, coeff_one, coeff_X, norm_div]

-- Complex leading coefficient, arbitrary phase, exterior roots; compare the actual
-- coefficient energy with the exact Mahler correction in degree three.
example : let p := C Complex.I * X ^ 3 + C (2 : ℂ)
    p.mahlerMeasure = 2 ∧ (∑ k ∈ p.support, ‖p.coeff k‖ ^ 2) = 5 := by
  obtain ⟨m, e⟩ := goncalves_mahlerMeasure_binomial (d := 3) (by decide) Complex.I_ne_zero 2
  norm_num at m
  refine ⟨m, ?_⟩; rw [← e, m]
  have top : (C Complex.I * X ^ 3 + C (2 : ℂ)).leadingCoeff = Complex.I := by
    have lt : (C (2 : ℂ)).degree < (C Complex.I * X ^ 3).degree := by
      rw [degree_C_mul_X_pow _ Complex.I_ne_zero]
      exact degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by decide : 0 < 3))
    rw [leadingCoeff_add_of_degree_lt' lt, leadingCoeff_mul]; simp
  rw [top]; norm_num [coeff_C_mul, coeff_X_pow, norm_mul]

end GoncalvesTest
