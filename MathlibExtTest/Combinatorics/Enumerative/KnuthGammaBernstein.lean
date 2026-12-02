/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import MathlibExt.Combinatorics.Enumerative.KnuthGammaBernstein
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Exact regressions for Adegoke's Bernstein identity -/

open Finset MetaMathlibExt
open Complex (Gamma I)

private lemma gammaBinom_at_zero (u : ℂ) (hu : -1 < u.re) : gammaBinom u 0 = 1 := by
  have h : Gamma (u + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  simp [gammaBinom, Complex.Gamma_one, h]

-- Direct small-argument Gamma calculation, independent of the proof's moment recurrences.
private lemma leftWeights_at_one :
    (1 / (2 : ℂ)) * gammaBinom 3 (3 / 2) * (gammaBinom 2 (1 / 2))⁻¹ = 1 ∧
    (1 / (4 : ℂ)) * gammaBinom 5 (5 / 2) * (gammaBinom 3 (1 / 2))⁻¹ = 4 / 3 := by
  have h₃ : Gamma (3 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num [Complex.div_ofNat_re])
  have h₅ : Gamma (5 / 2) = (3 / 2) * Gamma (3 / 2) := by
    rw [show (5 / 2 : ℂ) = 3 / 2 + 1 by ring, Complex.Gamma_add_one _ (by norm_num)]
  have h₇ : Gamma (7 / 2) = (5 / 2) * Gamma (5 / 2) := by
    rw [show (7 / 2 : ℂ) = 5 / 2 + 1 by ring, Complex.Gamma_add_one _ (by norm_num)]
  have h₄ : Gamma 4 = 6 := by norm_num [Nat.factorial]
  have h₆ : Gamma 6 = 120 := by norm_num [Nat.factorial]
  have h₂ : Gamma 3 = 2 := by simp
  unfold gammaBinom
  constructor
  all_goals
    norm_num [h₄, h₆, h₂, h₇, h₅, inv_div]
    field_simp [h₃]
    ring

private lemma gammaBinom_at_one (u : ℂ) (hu : 0 < u.re) : gammaBinom u 1 = u := by
  have h := Complex.Gamma_ne_zero_of_re_pos hu
  rw [gammaBinom, sub_add_cancel, show (1 : ℂ) + 1 = (1 : ℕ) + 1 by norm_num,
    Complex.Gamma_nat_eq_factorial, Complex.Gamma_add_one u (fun hz ↦ by simp [hz] at hu)]
  simp [h]

-- Degree two includes the last even coefficient. A nonreal x distinguishes the powers.
example :
    (∑ k ∈ range (2 + 1),
      ((2 : ℕ).choose k : ℂ) / 2 ^ k * gammaBinom (2 * k + 1) ((2 * k + 1) / 2) *
        (gammaBinom (k + 1) (1 / 2))⁻¹ * (1 - I) ^ k * I ^ (2 - k)) = 1 - 2 * I / 3 := by
  have h := knuth_poly_gammaBinom_mul_pow 2 1 (by norm_num) I
  rw [Complex.ofReal_one] at h
  rw [h]
  norm_num [Finset.sum_range_succ, gammaBinom_at_zero (1 / 2) (by norm_num [Complex.div_ofNat_re]),
    gammaBinom_at_one (3 / 2) (by norm_num [Complex.div_ofNat_re])]
  linear_combination (1 / 3 : ℂ) * Complex.I_sq

-- Check the same degree-two left side without using the main theorem or its helpers.
example : I ^ 2 + 2 * (1 - I) * I *
      (1 / (2 : ℂ) * gammaBinom 3 (3 / 2) * (gammaBinom 2 (1 / 2))⁻¹) +
      (1 - I) ^ 2 * (1 / (4 : ℂ) * gammaBinom 5 (5 / 2) * (gammaBinom 3 (1 / 2))⁻¹) =
    1 - 2 * I / 3 := by
  rw [leftWeights_at_one.1, leftWeights_at_one.2]
  linear_combination (1 / 3 : ℂ) * Complex.I_sq

-- Odd degree at x = 0: only the top Bernstein term remains, with two even terms on the right.
example :
    (1 / (8 : ℂ)) * gammaBinom 7 (7 / 2) * (gammaBinom 4 (1 / 2))⁻¹ = 2 := by
  have h := knuth_poly_gammaBinom_mul_pow 3 1 (by norm_num) 0
  norm_num [Finset.sum_range_succ, gammaBinom_at_zero (1 / 2) (by norm_num [Complex.div_ofNat_re]),
    gammaBinom_at_one (3 / 2) (by norm_num [Complex.div_ofNat_re])] at h
  exact h

-- Degree zero also works in the negative portion of the parameter domain.
example (x : ℂ) :
    gammaBinom (-(1 / 2)) (-(1 / 4)) * (gammaBinom (-(1 / 2)) (-(1 / 4)))⁻¹ = 1 := by
  have h := knuth_poly_gammaBinom_mul_pow 0 (-1 / 2) (by norm_num) x
  norm_num [Finset.sum_range_succ, gammaBinom_at_zero (-(1 / 4)) (by norm_num [Complex.div_ofNat_re])]
    at h
  exact h
