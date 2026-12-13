/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.FrullaniPeriodicTails
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

open Real Function Filter Set intervalIntegral Frullani
open scoped Topology

-- Jiří Lebl, Basic Analysis I, v6.3, §5.5, Exercise 5.5.5, p. 224. The two pieces
-- of the improper integral of 1/√|x| over [-1,1] converge independently; their sum is 4.
private lemma half_integral {r : ℝ} (hr : 0 < r) :
    (∫ x in r..1, 1 / √|x|) = 2 * (1 - √r) := by
  calc (∫ x in r..1, 1 / √|x|) = ∫ x in r..1, x ^ (-(1/2) : ℝ) := by
         apply integral_congr; intro x hx
         have hx' := (lt_min hr zero_lt_one).trans_le hx.1
         dsimp only; rw [abs_of_pos hx', rpow_neg hx'.le, sqrt_eq_rpow, one_div]
       _ = _ := by
         rw [integral_rpow (.inl (by norm_num)), show -(1/2:ℝ)+1 = 1/2 by norm_num, one_rpow,
           ← sqrt_eq_rpow]; ring

example : Tendsto (fun b : ℝ × ℝ => (∫ x in (-1 : ℝ)..-b.1, 1 / √|x|) +
    ∫ x in b.2..1, 1 / √|x|) ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 4) := by
  have hs : Tendsto (fun t : ℝ => 2 * (1 - √t)) (𝓝[>] 0) (𝓝 2) := by
    have H : Continuous (fun t : ℝ => 2 * (1 - √t)) := by fun_prop
    simpa using (H.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hl := (hs.comp (tendsto_fst (g := 𝓝[>] (0 : ℝ)))).add
    (hs.comp (tendsto_snd (f := 𝓝[>] (0 : ℝ))))
  norm_num at hl
  apply hl.congr'
  have H : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  filter_upwards [H.prod_mk H] with b hb
  have e := integral_comp_neg (a := b.1) (b := 1) (fun x : ℝ => 1 / √|x|)
  simp only [abs_neg] at e
  rw [← e, half_integral hb.1, half_integral hb.2]

private lemma sinlog_cont : ContinuousOn (fun x => sin (log x)) (Ioi (0 : ℝ)) :=
  continuous_sin.comp_continuousOn (continuousOn_log.mono fun _ hx => ne_of_gt hx)

-- Distinct endpoint phases yield a nonzero limit even though equal phases would cancel.
example : Tendsto (fun n : ℕ => ∫ x in exp (0 - n*(2*π))..exp (π + n*(2*π)),
    (sin (log x) - sin (log (exp π * x))) / x) atTop (𝓝 4) := by
  have H := tendsto_log_periodic_phases sinlog_cont continuous_sin continuous_sin
    (by positivity) (by positivity) sin_periodic sin_periodic pi_pos (by simp) (by simp) 0 π
  norm_num [integral_sin, ← two_mul] at H ⊢; exact H

-- A half-period does not give an independent two-endpoint limit, for any proposed value.
example (L : ℝ) : ¬ Tendsto (fun b : ℝ × ℝ => ∫ x in b.1..b.2,
    (sin (log x) - sin (log (exp π * x))) / x) ((𝓝[>] 0) ×ˢ atTop) (𝓝 L) := by
  intro H
  obtain ⟨hp, -, -⟩ := (tendsto_log_periodic_iff sinlog_cont continuous_sin continuous_sin
    (by positivity) (by positivity) sin_periodic sin_periodic pi_pos (by simp) (by simp)).mp H
  have h := hp (π / 2); rw [sin_add_pi, sin_pi_div_two] at h; norm_num at h

-- The endpoints have different mean levels despite persistent oscillation at both. A full
-- log-period gives limit 2π, not zero: the term 1/(1+x) has limits 1 and 0 at the two ends.
example : let f (x : ℝ) := sin (log x) + (1 + x)⁻¹
    Tendsto (fun b : ℝ × ℝ => ∫ x in b.1..b.2, (f x - f (exp (2*π) * x)) / x)
      ((𝓝[>] 0) ×ˢ atTop) (𝓝 (2*π)) := by
  intro f
  have hf : ContinuousOn f (Ioi 0) := sinlog_cont.add
    ((continuous_const.add continuous_id).continuousOn.inv₀
      (fun x hx => by change 1 + x ≠ 0; have := hx.out; linarith))
  have hp : Periodic (fun t => sin t + 1) (2*π) := fun t => congrArg (· + 1) (sin_periodic t)
  apply (tendsto_log_periodic_iff hf (continuous_sin.add_const 1) continuous_sin
    (by positivity) (by positivity) hp sin_periodic (by positivity) ?_ ?_).mpr
  · refine ⟨hp, sin_periodic, ?_⟩
    rw [integral_add (continuous_sin.intervalIntegrable ..) intervalIntegrable_const]
    simp [intervalIntegral.integral_const]
  · have H := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_exp_atBot
    simpa [f, add_sub_add_left_eq_sub] using
      ((H.inv₀ (by norm_num)).sub (tendsto_const_nhds (x := (1 : ℝ))))
  · have H : Tendsto (fun t : ℝ => 1 + exp t) atTop atTop := by
      rw [tendsto_atTop]; intro b
      filter_upwards [tendsto_exp_atTop.eventually_ge_atTop b] with t ht; linarith
    simpa [f, Function.comp_def] using tendsto_inv_atTop_zero.comp H
