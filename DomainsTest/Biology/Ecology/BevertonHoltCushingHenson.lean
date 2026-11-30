/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.BevertonHoltCushingHenson
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Topology
open WantedExt.Biology.Ecology.BevertonHoltCushingHensonWanted

private noncomputable def capacity (t : ℕ) : ℝ := if t % 2 = 0 then 1 else 2

private theorem capacity_pos (t : ℕ) : 0 < capacity t := by
  unfold capacity
  split <;> norm_num

private theorem capacity_periodic : Function.Periodic capacity 2 := by
  intro t
  simp [capacity]

-- Starting at 3/2, the first update at capacity 1 gives 6/5, and the second at
-- capacity 2 returns to 3/2. In particular, the positive orbit is not constant.
private theorem twoCycle : Function.Periodic (orbit 2 capacity (3 / 2)) 2 := by
  intro t
  induction t with
  | zero =>
      change orbit 2 capacity (3 / 2) 2 = orbit 2 capacity (3 / 2) 0
      rw [orbit_succ 2 capacity _ 1, orbit_succ 2 capacity _ 0, orbit_zero]
      norm_num [capacity]
  | succ t ih =>
      rw [show t + 1 + 2 = t + 2 + 1 by omega, orbit_succ 2 capacity _ (t + 2),
        orbit_succ 2 capacity _ t, capacity_periodic t, ih]

example : 0 < (3 / 2 : ℝ) ∧ Function.Periodic (orbit 2 capacity (3 / 2)) 2 ∧
    orbit 2 capacity (3 / 2) 1 = 6 / 5 := by
  refine ⟨by norm_num, twoCycle, ?_⟩
  rw [orbit_succ 2 capacity _ 0, orbit_zero]
  norm_num [capacity]

-- The two numerical steps impose x * (2x - 3) = 0 at a return, so positivity excludes zero.
example {x : ℝ} (hx : 0 < x) (hp : Function.Periodic (orbit 2 capacity x) 2) : x = 3 / 2 := by
  have h := hp 0
  change orbit 2 capacity x 2 = orbit 2 capacity x 0 at h
  rw [orbit_succ 2 capacity x 1, orbit_succ 2 capacity x 0, orbit_zero] at h
  norm_num [capacity] at h
  have h₁ : 0 < 1 + x := by positivity
  have h₂ : 0 < 2 + 2 * x / (1 + x) := by positivity
  have hmul := (div_eq_iff h₂.ne').mp h
  field_simp [h₁.ne'] at hmul
  have hfactor : x * (2 * x - 3) = 0 := by nlinarith only [hmul]
  have hlin := (mul_eq_zero.mp hfactor).resolve_left hx.ne'
  linarith

-- At period one, the orbit from 2 approaches the constant orbit from 1.
-- The explicit orbit from 2 is 2 / (2 - (1/2)^t), checked directly from the update.
example : Tendsto (fun t => orbit 2 (fun _ => 1) 2 t - orbit 2 (fun _ => 1) 1 t) atTop (𝓝 0) := by
  have hden (t : ℕ) : 0 < 2 - (1 / 2 : ℝ) ^ t :=
    sub_pos.mpr ((pow_le_one₀ (by norm_num) (by norm_num)).trans_lt (by norm_num))
  have hformula (t : ℕ) : orbit 2 (fun _ => 1) 2 t = 2 / (2 - (1 / 2 : ℝ) ^ t) := by
    induction t with
    | zero => rw [orbit_zero]; norm_num
    | succ t ih =>
        have hn := hden (t + 1)
        rw [pow_succ] at hn
        rw [orbit_succ, ih, pow_succ]
        norm_num only [mul_one, one_mul, show (2 : ℝ) - 1 = 1 by norm_num]
        have ht := hden t
        have hfour : 0 < 4 - (1 / 2 : ℝ) ^ t := by linarith only [ht]
        have hsum : 0 < 1 + 2 / (2 - (1 / 2 : ℝ) ^ t) := by positivity
        field_simp [ht.ne', hn.ne', hfour.ne', hsum.ne']
        ring_nf
        rw [← mul_sub, inv_mul_cancel₀ hfour.ne']
  have hfixed (t : ℕ) : orbit 2 (fun _ => 1) 1 t = 1 := by
    induction t with
    | zero => exact orbit_zero _ _ _
    | succ t ih => rw [orbit_succ, ih]; norm_num
  have hpow : Tendsto (fun t : ℕ => (1 / 2 : ℝ) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have htwo : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have hquot := htwo.div (htwo.sub hpow) (by norm_num : (2 : ℝ) - 0 ≠ 0)
  have hlim : Tendsto (orbit 2 (fun _ => 1) 2) atTop (𝓝 1) := by
    convert hquot.congr (fun t => (hformula t).symm) using 1
    norm_num
  simpa only [hfixed, sub_self] using hlim.sub_const 1

-- Public API client: convergence to the independently computed two-cycle.
example {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t => orbit 2 capacity x t - orbit 2 capacity (3 / 2) t) atTop (𝓝 0) := by
  obtain ⟨x₀, _, _, hunique, hlim⟩ :=
    exists_unique_periodic_attractor (by norm_num : (1 : ℝ) < 2) (by decide : 0 < (2 : ℕ))
      capacity_pos capacity_periodic
  rw [hunique (3 / 2) (by norm_num) twoCycle]
  exact hlim x hx
