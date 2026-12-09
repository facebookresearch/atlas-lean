/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.MarginalValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Checks for Charnov's marginal value theorem -/

open Domains.Biology.Ecology.MarginalValue
open Set

-- Michaelis–Menten patch gain `g(t) = t / (1 + t)` on `[0, ∞)`.
private noncomputable def mmGain (t : ℝ) : ℝ := t / (1 + t)

private lemma mmGain_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt mmGain (1 / (1 + t) ^ 2) t := by
  have h1 : (1 : ℝ) + t ≠ 0 := by linarith
  have h := (hasDerivAt_id' t).div ((hasDerivAt_id' t).const_add 1) h1
  convert h using 1
  · funext x; rfl
  · ring

private lemma mmGain_strictConcaveOn : StrictConcaveOn ℝ (Ici 0) mmGain := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hx1 : 0 < 1 + x := by linarith [mem_Ici.mp hx]
  have hy1 : 0 < 1 + y := by linarith [mem_Ici.mp hy]
  have hxy1 : 0 < 1 + (a * x + b * y) := by nlinarith [mem_Ici.mp hx, mem_Ici.mp hy]
  have hsq : 0 < a * b * (x - y) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  simp only [smul_eq_mul, mmGain]
  rw [lt_sub_iff_add_lt.symm]
  have hdiff : (a * x + b * y) / (1 + (a * x + b * y)) -
      (a * (x / (1 + x)) + b * (y / (1 + y))) =
      a * b * (x - y) ^ 2 / ((1 + (a * x + b * y)) * (1 + x) * (1 + y)) := by
    have hb_eq : b = 1 - a := by linarith
    field_simp [hx1.ne', hy1.ne', hxy1.ne']
    rw [hb_eq]
    ring
  have hpos : 0 < a * b * (x - y) ^ 2 / ((1 + (a * x + b * y)) * (1 + x) * (1 + y)) := by
    positivity
  linarith

private lemma mmGain_isGainFamily {ι : Type*} : IsGainFamily (fun _ : ι => mmGain) := by
  intro _
  refine ⟨by norm_num [mmGain], ?_, mmGain_strictConcaveOn.concaveOn, ?_⟩
  · intro x hx y hy hle
    have hx1 : 0 < 1 + x := by linarith [mem_Ici.mp hx]
    have hy1 : 0 < 1 + y := by linarith [mem_Ici.mp hy]
    simp only [mmGain]
    rw [div_le_div_iff₀ hx1 hy1]
    nlinarith
  · intro t ht
    exact (mmGain_hasDerivAt ht).differentiableAt.differentiableWithinAt

-- Two patch types with non-uniform weights `p true = 1/3`, `p false = 2/3` and travel time `τ = 1`.
private noncomputable def twoWeights (b : Bool) : ℝ := if b then 1 / 3 else 2 / 3

private lemma twoWeights_pos (b : Bool) : 0 < twoWeights b := by
  cases b <;> norm_num [twoWeights]

private lemma twoWeights_sum : ∑ b : Bool, twoWeights b = 1 := by
  simp [twoWeights]
  norm_num

private lemma twoPatch_rate_at_one :
    intakeRate twoWeights (fun _ => mmGain) 1 (fun _ => 1) = 1 / 4 := by
  simp [intakeRate, twoWeights, mmGain]
  norm_num

-- Sufficiency: `t* = (1, 1)` maximizes intake rate at `1 / 4` over all nonnegative allocations.
example (t : Bool → ℝ) (ht : ∀ b, 0 ≤ t b) :
    intakeRate twoWeights (fun _ => mmGain) 1 t ≤ 1 / 4 := by
  rw [← twoPatch_rate_at_one]
  refine isMaxOn_of_deriv_eq twoWeights twoWeights_pos twoWeights_sum (fun _ => mmGain)
    mmGain_isGainFamily 1 zero_lt_one (fun _ => 1) (fun _ => zero_lt_one) ?_ t ht
  intro _
  rw [twoPatch_rate_at_one, (mmGain_hasDerivAt zero_lt_one).deriv]
  norm_num

-- Edge case at boundary `t = (0, 0)`: intake rate is `0 ≤ 1 / 4`.
example : intakeRate twoWeights (fun _ => mmGain) 1 (fun _ => 0) ≤ 1 / 4 := by
  rw [← twoPatch_rate_at_one]
  refine isMaxOn_of_deriv_eq twoWeights twoWeights_pos twoWeights_sum (fun _ => mmGain)
    mmGain_isGainFamily 1 zero_lt_one (fun _ => 1) (fun _ => zero_lt_one) ?_
    (fun _ => 0) (fun _ => le_rfl)
  intro _
  rw [twoPatch_rate_at_one, (mmGain_hasDerivAt zero_lt_one).deriv]
  norm_num

-- Necessity: global optimality of `t* = (1, 1)` implies `g'(1) = 1 / 4`.
example : deriv mmGain 1 = 1 / 4 := by
  have hmax : ∀ t : Bool → ℝ, (∀ b, 0 ≤ t b) →
      intakeRate twoWeights (fun _ => mmGain) 1 t ≤
        intakeRate twoWeights (fun _ => mmGain) 1 (fun _ => 1) := by
    refine isMaxOn_of_deriv_eq twoWeights twoWeights_pos twoWeights_sum (fun _ => mmGain)
      mmGain_isGainFamily 1 zero_lt_one (fun _ => 1) (fun _ => zero_lt_one) ?_
    intro _
    rw [twoPatch_rate_at_one, (mmGain_hasDerivAt zero_lt_one).deriv]
    norm_num
  rw [← twoPatch_rate_at_one]
  exact deriv_eq_intakeRate_of_isMaxOn twoWeights twoWeights_pos twoWeights_sum (fun _ => mmGain)
    mmGain_isGainFamily 1 zero_lt_one (fun _ => 1) (fun _ => zero_lt_one) hmax true

-- Uniqueness: any nonnegative allocation attaining intake rate `1 / 4` equals `(1, 1)`.
example (t : Bool → ℝ) (ht : ∀ b, 0 ≤ t b)
    (heq : intakeRate twoWeights (fun _ => mmGain) 1 t = 1 / 4) : t = fun _ => 1 := by
  refine eq_of_intakeRate_eq twoWeights twoWeights_pos twoWeights_sum (fun _ => mmGain)
    mmGain_isGainFamily (fun _ => mmGain_strictConcaveOn) 1 zero_lt_one (fun _ => 1)
    (fun _ => zero_lt_one) ?_ t ht (heq.trans twoPatch_rate_at_one.symm)
  intro _
  rw [twoPatch_rate_at_one, (mmGain_hasDerivAt zero_lt_one).deriv]
  norm_num
