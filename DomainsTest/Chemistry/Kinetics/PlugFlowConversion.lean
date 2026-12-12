/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Kinetics.PlugFlowConversion
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Regression checks for plug-flow and stirred-tank conversion

The zero-rate and positive-rate cases are computed independently from the balances. An
order `-1` example checks that the ordering need not hold outside first-order kinetics.
-/

open Chemistry.PlugFlow Engineering.Process Set

-- A hand-computed constant solution has zero distance from the named steady state:
-- over one time unit a nonzero distance would strictly decay.
private lemma steady_of_constant_solution {k outlet : ℝ} (hk : 0 ≤ k)
    (h : CSTR.solution 4 2 k 3 outlet 1 = outlet) : CSTR.steady 4 2 k 3 = outlet := by
  have hd := CSTR.abs_sub_steady_eq 4 2 k 3 outlet 1
  rw [h] at hd
  have he : Real.exp (-(2 / 4 + k) * 1) < 1 := by
    apply Real.exp_lt_one_iff.mpr
    linarith
  have hz : |outlet - CSTR.steady 4 2 k 3| * (1 - Real.exp (-(2 / 4 + k) * 1)) = 0 := by
    linear_combination hd
  have heq := (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr he.ne')
  exact (sub_eq_zero.mp (abs_eq_zero.mp heq)).symm

-- At k = 0 the constant plug-flow profile satisfies the balance, and both conversions vanish.
example :
    (∀ v ∈ Icc (0 : ℝ) 4,
      HasDerivWithinAt (fun _ ↦ (3 : ℝ)) ((2 : ℝ)⁻¹ • (-(0 : ℝ) * 3)) (Icc 0 4) v) ∧
      1 - (3 : ℝ) / 3 = 0 ∧ 1 - CSTR.steady 4 2 0 3 / 3 = 0 := by
  have hs : CSTR.steady 4 2 0 3 = 3 := steady_of_constant_solution (by norm_num) (by
    rw [CSTR.solution_eq]
    norm_num)
  refine ⟨fun v _ ↦ ?_, by norm_num, by rw [hs]; norm_num⟩
  simpa only [neg_zero, zero_mul, smul_zero] using hasDerivWithinAt_const v (Icc 0 4) (3 : ℝ)

private lemma unit_da_profile_deriv (v : ℝ) :
    HasDerivWithinAt (fun s : ℝ ↦ 3 * Real.exp (-(s / 4)))
      ((2 : ℝ)⁻¹ • (-(1 / 2) * (3 * Real.exp (-(v / 4))))) (Icc 0 4) v := by
  have h := (((hasDerivAt_id' v).div_const 4).neg.exp).const_mul 3
  apply h.hasDerivWithinAt.congr_deriv
  simp only [Pi.neg_apply, smul_eq_mul]
  ring

-- V = 4, Q = 2, k = 1/2 give Da = 1. Use exp(1) > 2 rather than the comparison theorem.
example :
    (∀ v ∈ Icc (0 : ℝ) 4,
      HasDerivWithinAt (fun s : ℝ ↦ 3 * Real.exp (-(s / 4)))
        ((2 : ℝ)⁻¹ • (-(1 / 2) * (3 * Real.exp (-(v / 4))))) (Icc 0 4) v) ∧
      1 - (3 * Real.exp (-(4 / 4))) / 3 = 1 - Real.exp (-1) ∧
      1 - CSTR.steady 4 2 (1 / 2) 3 / 3 = 1 / 2 ∧
      1 - CSTR.steady 4 2 (1 / 2) 3 / 3 < 1 - (3 * Real.exp (-(4 / 4))) / 3 := by
  have hp : 1 - (3 * Real.exp (-(4 / 4))) / 3 = 1 - Real.exp (-1) := by
    norm_num
  have hs : CSTR.steady 4 2 (1 / 2) 3 = 3 / 2 :=
    steady_of_constant_solution (by norm_num) (by rw [CSTR.solution_eq]; norm_num)
  have hc : 1 - CSTR.steady 4 2 (1 / 2) 3 / 3 = 1 / 2 := by rw [hs]; norm_num
  refine ⟨fun v _ ↦ unit_da_profile_deriv v, hp, hc, ?_⟩
  rw [hp, hc, Real.exp_neg]
  have he : (2 : ℝ) < Real.exp 1 := by
    rw [← show (1 : ℝ) + 1 = 2 by norm_num]
    exact Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
  have hi := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) he
  rw [one_div] at hi
  linarith

-- Client: compare the same plug-flow profile with a larger tank at the same residence time.
example :
    1 - CSTR.steady 8 4 (1 / 2) 3 / 3 < 1 - (3 * Real.exp (-(4 / 4))) / 3 := by
  obtain ⟨_, _, hle, heq⟩ :=
    first_order_conversion_comparison (V_R := 4) (Q := 2) (V_T := 8) (Q_T := 4)
      (k := 1 / 2) (cAf := 3) (c := fun s ↦ 3 * Real.exp (-(s / 4)))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (fun v _ ↦ unit_da_profile_deriv v)
  exact lt_of_le_of_ne hle fun h ↦ (by norm_num : (1 / 2 : ℝ) ≠ 0) (heq.mp h.symm)

-- Order -1, feed 1, k = 1/4 and residence time 1: the CSTR now converts more.
example :
    let c (t : ℝ) := Real.sqrt (1 - t / 2)
    c 0 = 1 ∧
      (∀ t ∈ Icc 0 1, HasDerivWithinAt c (-(1 / 4) / c t) (Icc 0 1) t) ∧
      c 1 = 1 / Real.sqrt 2 ∧
      1 - (1 / 2 : ℝ) = (1 / 4) / (1 / 2) ∧ 1 - c 1 < 1 - (1 / 2 : ℝ) := by
  intro c
  have hout : c 1 = 1 / Real.sqrt 2 := by
    dsimp only [c]
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1),
      Real.sqrt_one]
  refine ⟨by norm_num [c], ?_, hout, by norm_num, ?_⟩
  · intro t ht
    have hpos : 0 < 1 - t / 2 := by linarith [ht.2]
    have hd := (((hasDerivAt_id' t).div_const 2).const_sub 1).sqrt hpos.ne'
    apply hd.hasDerivWithinAt.congr_deriv
    have hs : 0 < c t := Real.sqrt_pos.2 hpos
    change -(1 / 2) / (2 * c t) = -(1 / 4) / c t
    field_simp [hs.ne']
    ring
  · rw [hout]
    apply sub_lt_sub_left
    rw [lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

-- Client: the whole-page theorem pins the order `-1` outlet of the explicit profile above.
example :
    Real.sqrt (1 - 1 / 2) = 1 / Real.sqrt 2 := by
  obtain ⟨_, _, h⟩ := first_order_conversion_ordering_and_order_neg_one_reversal
  obtain ⟨_, huniq, _, _⟩ := h (1 / 4) 1 (by norm_num) (by norm_num)
  refine huniq (fun t ↦ Real.sqrt (1 - t / 2)) (by norm_num) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · exact Real.sqrt_pos.2 (by linarith [ht.2])
  · have hpos : 0 < 1 - t / 2 := by linarith [ht.2]
    have hd := (((hasDerivAt_id' t).div_const 2).const_sub 1).sqrt hpos.ne'
    apply hd.hasDerivWithinAt.congr_deriv
    have hs : 0 < Real.sqrt (1 - t / 2) := Real.sqrt_pos.2 hpos
    change -(1 / 2) / (2 * Real.sqrt (1 - t / 2)) = -(1 / 4 / Real.sqrt (1 - t / 2))
    field_simp
    ring

-- Client: at `Da = 1` the first-order inequality is strict.
example : (1 : ℝ) / (1 + 1) < 1 - Real.exp (-1) := by
  obtain ⟨h, _, _⟩ := first_order_conversion_ordering_and_order_neg_one_reversal
  obtain ⟨hle, hiff⟩ := h 1 (by norm_num)
  exact lt_of_le_of_ne hle fun heq ↦ (by norm_num : (1 : ℝ) ≠ 0) (hiff.mp heq.symm)
