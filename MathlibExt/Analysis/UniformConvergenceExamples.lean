/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Uniform convergence of e^{x/n}/n and of products

The functions $e^{x/n}/n$ tend to zero at every point, uniformly on the unit interval but not on
the whole line, where $e^{x/n}/n$ reaches $2$ at $x=n\log(2n)$. Squaring the uniformly convergent
sequence $x+1/n$ produces the cross term $2x/n$, which is not uniformly small on the line.
-/

public section

open Filter Set Topology

namespace Real

/-- **Pointwise limit of e^{x/n}/n.** For every real $x$, $e^{x/n}/n\to0$ as $n\to\infty$, the
sequence being indexed by $n\ge1$.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, Exercise
6.1.2(a), p. 232, https://www.jirka.org/ra/. The problem asks to find the limit; its value zero is
derived here. -/
theorem tendsto_exp_div_nat_div_nat (x : ℝ) :
    Tendsto (fun n : ℕ ↦ exp (x / ((n : ℝ) + 1)) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ exp (x / ((n : ℝ) + 1))) atTop (𝓝 1) := by
    have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul x
    rw [mul_zero] at h0
    have h := (continuous_exp.tendsto 0).comp h0
    simpa [div_eq_mul_inv, Function.comp_def] using h
  have h2 := h1.mul (tendsto_one_div_add_atTop_nhds_zero_nat)
  simpa [div_eq_mul_inv] using h2

/-- **The convergence of e^{x/n}/n is not uniform on the real line.** The functions
$e^{x/n}/n$, indexed by $n\ge1$, do not converge to $0$ uniformly on $\mathbb R$.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, Exercise
6.1.2(b), p. 232, https://www.jirka.org/ra/. The book asks whether the convergence is uniform;
the answer, no, is derived here. -/
theorem not_tendstoUniformly_exp_div_nat_div_nat :
    ¬ TendstoUniformly (fun (n : ℕ) (x : ℝ) ↦ exp (x / ((n : ℝ) + 1)) / ((n : ℝ) + 1)) 0
      atTop := by
  intro hu
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.mp hu 1 one_pos).exists
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h := hn (((n : ℝ) + 1) * log (2 * ((n : ℝ) + 1)))
  rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs, mul_div_cancel_left₀ _ hpos.ne',
    exp_log (by positivity), mul_div_cancel_right₀ _ hpos.ne', abs_two] at h
  norm_num at h

/-- **The convergence of e^{x/n}/n is uniform on the unit interval.** The functions
$e^{x/n}/n$, indexed by $n\ge1$, converge to $0$ uniformly on $[0,1]$.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, Exercise
6.1.2(c), p. 232, https://www.jirka.org/ra/. The book asks whether the convergence is uniform;
the answer, yes, is derived here. -/
theorem tendstoUniformlyOn_exp_div_nat_div_nat_Icc :
    TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) ↦ exp (x / ((n : ℝ) + 1)) / ((n : ℝ) + 1)) 0
      atTop (Icc 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim : Tendsto (fun n : ℕ ↦ exp 1 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (exp 1)
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn x hx
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs, abs_of_pos (by positivity)]
  refine lt_of_le_of_lt ?_ hn
  rw [div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (by positivity)
  rw [div_le_one hpos]
  linarith [hx.2, n.cast_nonneg (α := ℝ)]

/-- **Products of uniformly convergent sequences need not converge uniformly.** There are
sequences $f_n\to f$ and $g_n\to g$ converging uniformly on $\mathbb R$ such that $f_ng_n$ does not
converge uniformly to $fg$ on $\mathbb R$.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, Exercise
6.1.6, p. 232, https://www.jirka.org/ra/. The proof takes $f_n(x)=g_n(x)=x+1/n$ and
$f(x)=g(x)=x$, indexed by $n\ge1$, following the hint of the exercise. The hint specifies the
common identity limit, not the explicit perturbation by 1/n, which is derived here. -/
theorem exists_tendstoUniformly_not_tendstoUniformly_mul :
    ∃ (f g : ℕ → ℝ → ℝ) (F G : ℝ → ℝ), TendstoUniformly f F atTop ∧
      TendstoUniformly g G atTop ∧
      ¬ TendstoUniformly (fun n x ↦ f n x * g n x) (fun x ↦ F x * G x) atTop := by
  have hu : TendstoUniformly (fun (n : ℕ) (x : ℝ) ↦ x + 1 / ((n : ℝ) + 1)) id atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)]
      with n hn x
    rw [Real.dist_eq, id, show x - (x + 1 / ((n : ℝ) + 1)) = -(1 / ((n : ℝ) + 1)) by ring,
      abs_neg, abs_of_pos (by positivity)]
    exact hn
  refine ⟨_, _, id, id, hu, hu, fun hm ↦ ?_⟩
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.mp hm 1 one_pos).exists
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h := hn ((n : ℝ) + 1)
  have heq : id ((n : ℝ) + 1) * id ((n : ℝ) + 1) -
      (((n : ℝ) + 1) + 1 / ((n : ℝ) + 1)) * (((n : ℝ) + 1) + 1 / ((n : ℝ) + 1)) =
      -(2 + (1 / ((n : ℝ) + 1)) ^ 2) := by
    simp only [id]; field_simp; ring
  rw [Real.dist_eq, heq, abs_neg, abs_of_pos (by positivity)] at h
  nlinarith [sq_nonneg (1 / ((n : ℝ) + 1))]

end Real
