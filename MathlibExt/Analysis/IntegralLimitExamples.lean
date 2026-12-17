/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Limits of integrals and a non-uniform pointwise limit

Dividing an integrand by $n$, or damping it by $e^{-nx^2}$ away from the origin, sends the
integrals to zero. Moving tents
of height one converge pointwise to zero on the closed unit interval without converging uniformly
even on the open interval.
-/

public section

open Filter Set Topology MeasureTheory intervalIntegral

namespace Real

/-- **Integrals of an integrand divided by n tend to zero.** For every function
$f:\mathbb R\to\mathbb R$, the integrals $\int_0^1 f(x)/n\,dx$ tend to zero as the positive
integer $n$ tends to infinity. Only the values of $f$ on $[0,1]$ matter; the integral is taken
to be zero if the integrand is not interval integrable.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, Exercise
6.2.3, p. 243, https://www.jirka.org/ra/; the exercise asks for the limit when $f$ is Riemann
integrable. The value zero and the extension to arbitrary $f$ under the convention above are
derived here. -/
theorem tendsto_integral_div_nat (f : ℝ → ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ x in (0 : ℝ)..1, f x / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  simp_rw [intervalIntegral.integral_div]
  simpa [div_eq_mul_inv] using
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (∫ x in (0 : ℝ)..1, f x))

/-- **Integrals of a damped Gaussian away from the origin tend to zero.**
As the nonnegative integer $n$ tends to infinity, $\int_1^2 e^{-nx^2}\,dx$ tends to zero.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, Exercise
6.2.4, p. 243, https://www.jirka.org/ra/. -/
theorem tendsto_integral_exp_neg_mul_sq :
    Tendsto (fun n : ℕ ↦ ∫ x in (1 : ℝ)..2, exp (-(n * x ^ 2))) atTop (𝓝 0) := by
  have hb : ∀ n : ℕ, ‖∫ x in (1 : ℝ)..2, exp (-(n * x ^ 2))‖ ≤ exp (-(n : ℝ)) * |2 - 1| := by
    intro n
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
    rw [uIoc_of_le (by norm_num)] at hx
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp, neg_le_neg_iff]
    have hx1 : 1 ≤ x ^ 2 := one_le_pow₀ hx.1.le
    nlinarith [n.cast_nonneg (α := ℝ)]
  refine squeeze_zero_norm hb ?_
  have h := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  simpa using h.mul_const (|(2 : ℝ) - 1|)

/-- **A pointwise limit that is continuous but not uniform.** There are continuous functions
$f_n:\mathbb R\to\mathbb R$ with $f_n(x)\to0$ for every $x\in[0,1]$ such that $f_n$ does not
converge to $0$ uniformly on $(0,1)$. Uniform convergence on $[0,1]$ would imply uniform
convergence on $(0,1)$ by restriction, so it fails on $[0,1]$ as well.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, Exercise 6.2.5
and the note after it, p. 243, https://www.jirka.org/ra/. The height-one tents, their global
continuity, and their particular zero limit are derived here. -/
theorem exists_continuous_tendsto_zero_not_tendstoUniformlyOn :
    ∃ f : ℕ → ℝ → ℝ, (∀ n, Continuous (f n)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) ∧
      ¬ TendstoUniformlyOn f 0 atTop (Ioo 0 1) := by
  refine ⟨fun n x ↦ max 0 (1 - |((n : ℝ) + 2) * x - 1|), fun n ↦ by fun_prop, ?_, ?_⟩
  · intro x hx
    rcases hx.1.eq_or_lt with rfl | hx0
    · simp
    · refine tendsto_const_nhds.congr' ?_
      -- once `(n + 2) x ≥ 2`, the tent vanishes at `x`
      have h := (tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := (2 : ℝ)))).atTop_mul_const hx0
      filter_upwards [h.eventually_ge_atTop 2] with n hn
      rw [eq_comm, max_eq_left]
      rw [abs_of_nonneg (by linarith)]
      linarith
  · intro hu
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hu (1 / 2) (by norm_num)).exists
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hmem : 1 / ((n : ℝ) + 2) ∈ Ioo (0 : ℝ) 1 :=
      ⟨by positivity, by rw [div_lt_one hpos]; linarith [n.cast_nonneg (α := ℝ)]⟩
    have h := hn _ hmem
    rw [Pi.zero_apply, mul_one_div_cancel hpos.ne', sub_self, abs_zero, sub_zero,
      max_eq_right zero_le_one, dist_zero_left, norm_one] at h
    norm_num at h

end Real
