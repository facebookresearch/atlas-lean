/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# A logarithmic integral for shifted reciprocal squares

The geometric series inside the integral separates the kernel into logarithmic moments.
A parameter in the denominator also weights the series, including at both endpoints.
-/

public section

open Set Filter Real MeasureTheory intervalIntegral
open scoped Topology

namespace MeasureTheory

private lemma moment_integrable {q : ℝ} (hq : 0 ≤ q) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ q * -log x) volume 0 1 :=
  intervalIntegrable_log'.neg.continuousOn_mul (continuous_rpow_const hq).continuousOn

private lemma log_moment {q : ℝ} (hq : 0 ≤ q) :
    (∫ x in Ioo (0 : ℝ) 1, x ^ q * -log x) = 1 / (q + 1) ^ 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hpos : 0 < q + 1 := by linarith
  let F (x : ℝ) := x ^ (q + 1) / (q + 1) ^ 2 - log x * x ^ (q + 1) / (q + 1)
  have hd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt F (x ^ q * -log x) x := by
    have hp := hasDerivAt_rpow_const (p := q + 1) (Or.inl hx.1.ne')
    apply ((hp.div_const _).sub (((hasDerivAt_log hx.1.ne').mul hp).div_const _)).congr_deriv
    rw [add_sub_cancel_right, Real.rpow_add hx.1, Real.rpow_one]
    field_simp [hx.1.ne', hpos.ne']
    ring
  have h0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hp := ((continuous_rpow_const hpos.le).continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [F, zero_rpow hpos.ne'] using (hp.div_const ((q + 1) ^ 2)).sub
      ((tendsto_log_mul_rpow_nhdsGT_zero hpos).div_const (q + 1))
  have hc : ContinuousAt F 1 := by dsimp [F]; fun_prop (disch := norm_num)
  have he := integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hd (moment_integrable hq) h0
    hc.continuousWithinAt
  simpa [F] using he

/-- **A weighted series of shifted reciprocal squares equals a logarithmic integral.**
For $p\ge0$ and $0\le r\le1$, the series with terms $r^n/(p+n+1)^2$ for $n\ge0$
converges to the integral over $(0,1)$ of $(-\log x)x^p/(1-rx)$.

Source: derived here. The case $p>0$, $r=1$ is posed as an exercise in Richard F. Bass,
*Real Analysis for Graduate Students*, version 5.0, §7.5, Exercise 7.19, p. 66,
https://bass.math.uconn.edu/. The hint on p. 426 expands the geometric factor, interchanges
nonnegative sums with integrals by monotone convergence, and evaluates the logarithmic moments
by integration by parts. The parameter $r$ and the endpoint $p=0$ are added here. -/
theorem hasSum_weighted_reciprocal_sq_log_integral {p r : ℝ} (hp : 0 ≤ p) (hr : r ∈ Icc 0 1) :
    HasSum (fun n : ℕ ↦ r ^ n / (p + n + 1) ^ 2)
      (∫ x in Ioo (0 : ℝ) 1, x ^ p * -log x / (1 - r * x)) := by
  let F (n : ℕ) (x : ℝ) := r ^ n * (x ^ (p + n) * -log x)
  have hi (n : ℕ) : IntegrableOn (F n) (Ioo 0 1) := by
    have h := (moment_integrable (q := p + n) (by positivity)).1.mono_set Ioo_subset_Ioc_self
    exact h.const_mul _
  have hm (n : ℕ) : (∫ x in Ioo (0 : ℝ) 1, F n x) = r ^ n / (p + n + 1) ^ 2 := by
    simp only [F, integral_const_mul, log_moment (q := p + n) (by positivity)]
    ring
  have hpos (n : ℕ) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : 0 ≤ F n x := by
    dsimp only [F]
    exact mul_nonneg (pow_nonneg hr.1 _) (mul_nonneg (rpow_nonneg hx.1.le _)
      (neg_nonneg.mpr (log_nonpos hx.1.le hx.2.le)))
  have hs : Summable (fun n : ℕ ↦ 1 / (p + n + 1) ^ 2) := by
    have h := (Real.summable_one_div_nat_add_rpow (p + 1) 2).mpr (by norm_num)
    refine h.congr fun n ↦ ?_
    rw [abs_of_nonneg (by positivity), show (2 : ℝ) = (2 : ℕ) by norm_num, rpow_natCast]
    ring
  have hn : Summable (fun n : ℕ ↦ ∫ x in Ioo (0 : ℝ) 1, ‖F n x‖) := by
    refine hs.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [setIntegral_congr_fun measurableSet_Ioo (fun x hx ↦ Real.norm_of_nonneg (hpos n x hx)), hm]
    exact div_le_div_of_nonneg_right (pow_le_one₀ hr.1 hr.2) (sq_nonneg _)
  have he (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      (∑' n, F n x) = x ^ p * -log x / (1 - r * x) := by
    have hgeo := hasSum_geometric_of_lt_one (mul_nonneg hr.1 hx.1.le)
      ((mul_le_of_le_one_left hx.1.le hr.2).trans_lt hx.2)
    have H := (hgeo.mul_left (x ^ p * -log x)).congr_fun (g := fun n ↦ F n x) fun n ↦ by
      simp only [F, Real.rpow_add hx.1, rpow_natCast, mul_pow]; ring
    exact H.tsum_eq.trans (div_eq_mul_inv _ _).symm
  have H := hasSum_integral_of_summable_integral_norm hi hn
  simpa only [hm, setIntegral_congr_fun measurableSet_Ioo he] using H

/-- **The logarithmic integral equals the sum of the shifted reciprocal squares.**
For each real $p>0$, the function $x\mapsto -x^p\log(x)/(1-x)$ is Lebesgue integrable
on the unit interval, and its integral from zero to one equals $\sum_{k=1}^\infty (p+k)^{-2}$.

Source: the identity is posed as an exercise in Richard F. Bass, *Real Analysis for Graduate
Students*, version 5.0, §7.5, Exercise 7.19, p. 66, https://bass.math.uconn.edu/. The hint
on p. 426 uses the geometric expansion and monotone convergence, and obtains each moment by
parts. Integrability is made explicit here. -/
theorem integral_log_div_one_sub_eq_tsum_shifted_squares {p : ℝ} (hp : 0 < p) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ p * -log x / (1 - x)) volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, x ^ p * -log x / (1 - x)) = ∑' n : ℕ, 1 / (p + n + 1) ^ 2 := by
  have h : HasSum (fun n : ℕ ↦ 1 / (p + n + 1) ^ 2)
      (∫ x in (0 : ℝ)..1, x ^ p * -log x / (1 - x)) := by
    simpa only [integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, one_pow, one_mul] using
      hasSum_weighted_reciprocal_sq_log_integral hp.le
        (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  refine ⟨?_, h.tsum_eq.symm⟩
  by_contra hn
  have hl := le_hasSum h 0 (fun n _ ↦ by positivity)
  rw [intervalIntegral.integral_undef hn] at hl
  exact (not_le_of_gt (by positivity)) hl

end MeasureTheory
