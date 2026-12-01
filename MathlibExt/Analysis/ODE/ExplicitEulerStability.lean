/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.ODE.TimeStepping.EulerStability

/-!
# Exact decay and explicit Euler stability

The exact flow of `x' = -a * x` decays for `a > 0`, even when sampled at
arbitrarily large positive time steps. The explicit Euler sequence instead
has three regimes: decay, critical alternation, and divergence in absolute value.

## References

* E. Süli, *Numerical Solution of Ordinary Differential Equations*, §2.5,
  pp. 19–20, <https://people.maths.ox.ac.uk/suli/nsodes.pdf>.
* `scalarEuler_real_tendsto_zero_iff` supplies the scalar absolute-stability threshold.
-/

open Filter Topology

namespace MathlibExt.Analysis.ODE.TimeStepping

private theorem exact_decay_formula {a : ℝ} {x : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (-a * x t) t) (t : ℝ) :
    x t = Real.exp (-a * t) * x 0 := by
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ => Real.exp (a * r) * x r) 0 s := by
    have he : HasDerivAt (fun r : ℝ => Real.exp (a * r)) (Real.exp (a * s) * a) s := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id s).const_mul a).exp
    have hz : Real.exp (a * s) * a * x s + Real.exp (a * s) * (-a * x s) = 0 := by
      ring
    simpa only [hz] using he.fun_mul (hx s)
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  change Real.exp (a * t) * x t = Real.exp (a * 0) * x 0 at hc
  calc
    x t = Real.exp (-a * t) * (Real.exp (a * t) * x t) := by
      rw [← mul_assoc, ← Real.exp_add, show -a * t + a * t = 0 by ring,
        Real.exp_zero, one_mul]
    _ = Real.exp (-a * t) * x 0 := by rw [hc]; simp

/-- **Exact decay versus explicit Euler.** Let `a` and the step `h` be positive.
A family `v x₀` of Euler sequences for `x' = -a * x`, starting from `x₀`, has
amplification factor `1 - h * a`. Every exact trajectory is exponential and
converges to zero, as do its samples with amplification factor `exp (-a * h)`.
In contrast, all Euler sequences converge to zero exactly when `0 < h * a < 2`.
At `h * a = 2` the iterates alternate, and for `2 < h * a` the magnitude tends
to infinity for each nonzero initial value. -/
public theorem scalarDecay_euler_vs_exact {a h : ℝ} (ha : 0 < a) (hh : 0 < h)
    (v : ℝ → ℕ → ℝ) (hzero : ∀ x₀, v x₀ 0 = x₀)
    (hstep : ∀ x₀ n, v x₀ (n + 1) = v x₀ n - h * a * v x₀ n) :
    (∀ x₀ n, v x₀ n = (1 - h * a) ^ n * x₀) ∧
    (∀ x : ℝ → ℝ, (∀ t, HasDerivAt x (-a * x t) t) →
      (∀ t, x t = Real.exp (-a * t) * x 0) ∧ Tendsto x atTop (𝓝 0) ∧
      (∀ n : ℕ, x (n * h) = Real.exp (-a * h) ^ n * x 0) ∧
      Tendsto (fun n : ℕ => x (n * h)) atTop (𝓝 0)) ∧
    ((∀ x₀, Tendsto (v x₀) atTop (𝓝 0)) ↔ 0 < h * a ∧ h * a < 2) ∧
    (h * a = 2 → ∀ x₀ n, v x₀ n = (-1 : ℝ) ^ n * x₀) ∧
    (2 < h * a → ∀ x₀, x₀ ≠ 0 → Tendsto (fun n => |v x₀ n|) atTop atTop) := by
  have hp (x₀ : ℝ) (n : ℕ) : v x₀ n = (1 - h * a) ^ n * x₀ := by
    induction n with
    | zero => simpa using hzero x₀
    | succ n ih => rw [hstep, ih, pow_succ]; ring
  refine ⟨hp, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have he := exact_decay_formula hx
    have hlin : Tendsto (fun t : ℝ => a * t) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos ha).mpr tendsto_id
    have hdec := Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
    have hmul : Tendsto (fun t : ℝ => Real.exp (-(a * t)) * x 0) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, zero_mul] using hdec.mul_const (x 0)
    have hd : Tendsto x atTop (𝓝 0) := hmul.congr fun t => by
      simpa only [neg_mul] using (he t).symm
    have hs (n : ℕ) : x (n * h) = Real.exp (-a * h) ^ n * x 0 := by
      rw [he, ← Real.exp_nat_mul]
      congr 2
      ring
    have hr : ‖Real.exp (-a * h)‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha) hh
    have hpow := tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mpr hr
    refine ⟨he, hd, hs, ?_⟩
    exact (by simpa only [zero_mul] using hpow.mul_const (x 0) :
      Tendsto (fun n : ℕ => Real.exp (-a * h) ^ n * x 0) atTop (𝓝 0)).congr
      fun n => (hs n).symm
  · have hv (x₀ : ℝ) : v x₀ = fun n => (1 + h * -a) ^ n * x₀ := by
      funext n
      simpa only [sub_eq_add_neg, mul_neg] using hp x₀ n
    simp only [hv]
    rw [scalarEuler_real_tendsto_zero_iff (neg_lt_zero.mpr ha) hh,
      abs_neg, abs_of_pos ha, lt_div_iff₀ ha]
    exact ⟨fun hb => ⟨mul_pos hh ha, hb⟩, And.right⟩
  · intro hc x₀ n
    rw [hp, show 1 - h * a = -1 by linarith]
  · intro hu x₀ hx₀
    have hr : 1 < |1 - h * a| := by
      rw [abs_of_neg (by linarith)]
      linarith
    have hs := (tendsto_pow_atTop_atTop_of_one_lt hr).const_mul_atTop (abs_pos.mpr hx₀)
    refine hs.congr ?_
    intro n
    rw [hp, abs_mul, abs_pow, mul_comm]

end MathlibExt.Analysis.ODE.TimeStepping
