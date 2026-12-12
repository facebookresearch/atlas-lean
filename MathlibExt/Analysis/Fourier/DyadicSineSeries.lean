/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A dyadic sine series at the critical amplitude -/

public section

open Filter

namespace Real

/-- **The dyadic sine series.** For real $x$, this is the sum of the sines with frequencies
$2^k$ and amplitudes $2^{-k}$, starting at $k=1$.

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/), v6.3, §11.8,
Exercise 11.8.1, p. 205, for the series specified there. -/
@[expose]
noncomputable def dyadicSineSeries (x : ℝ) : ℝ :=
  ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * sin (2 ^ (k + 1) * x)

private theorem coeff_summable : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) :=
  (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))

private theorem term_bound (k : ℕ) (x : ℝ) :
    ‖(1 / 2 : ℝ) ^ (k + 1) * sin (2 ^ (k + 1) * x)‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (k + 1))]
  exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)

/-- **Uniform and absolute convergence of the dyadic sine series.** The partial sums with
frequencies $2^1,\ldots,2^N$ converge uniformly on the entire real line. The sum is continuous
and the series converges absolutely at every real argument.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/),
v6.3, §11.8, Exercise 11.8.1, p. 205. -/
theorem dyadicSineSeries_convergence :
    TendstoUniformly (fun N x => ∑ k ∈ Finset.range N,
      (1 / 2 : ℝ) ^ (k + 1) * sin (2 ^ (k + 1) * x)) dyadicSineSeries atTop ∧
    (∀ x : ℝ, Summable (fun k : ℕ => |(1 / 2 : ℝ) ^ (k + 1) * sin (2 ^ (k + 1) * x)|)) ∧
      Continuous dyadicSineSeries := by
  refine ⟨tendstoUniformly_tsum_nat coeff_summable term_bound, fun x => ?_, ?_⟩
  · exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => term_bound k x) coeff_summable
  · exact continuous_tsum (fun _ => by fun_prop) coeff_summable term_bound

/-- **Doubling identity for the dyadic sine series.** For the real dyadic sine sum $S$,
$2S(x)=\sin(2x)+S(2x)$ at every real $x$.

Source: derived here for the series of Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/),
v6.3, §11.8, Exercise 11.8.1, p. 205; the exercise does not state the identity. -/
theorem two_mul_dyadicSineSeries (x : ℝ) :
    2 * dyadicSineSeries x = sin (2 * x) + dyadicSineSeries (2 * x) := by
  let t (k : ℕ) (y : ℝ) := (1 / 2 : ℝ) ^ (k + 1) * sin (2 ^ (k + 1) * y)
  have hs : Summable (fun k => t k x) := Summable.of_norm_bounded coeff_summable (term_bound · x)
  change 2 * (∑' k, t k x) = _ + ∑' k, t k (2 * x)
  rw [hs.tsum_eq_zero_add, mul_add, ← tsum_mul_left]
  congr 1
  · norm_num [t, ← mul_assoc]
  · apply tsum_congr
    intro k
    dsimp only [t]
    rw [pow_succ (1 / 2 : ℝ) (k + 1), pow_succ (2 : ℝ) (k + 1), mul_assoc]
    ring_nf

private theorem dyadicSineSeries_add_pi_mul (x : ℝ) (m : ℤ) :
    dyadicSineSeries (x + m * π) = dyadicSineSeries x := by
  apply tsum_congr
  intro k
  congr 1
  convert sin_add_int_mul_two_pi (2 ^ (k + 1) * x) ((2 : ℤ) ^ k * m) using 2
  push_cast
  ring

open scoped Topology

/-- **Dyadic secant slopes grow linearly with the scale index.** For the real dyadic sine
sum $S$, set $h_n=\pi/2^n$. Then $S(h_n)/(n h_n)$ tends to $1$ as $n$ tends to infinity.

Source: derived here for the series in Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/),
v6.3, §11.8, Exercise 11.8.1, p. 205; the quantitative limit is not stated there. -/
theorem tendsto_dyadicSineSeries_normalized_slope :
    Tendsto (fun n : ℕ => dyadicSineSeries (π / 2 ^ n) / (n * (π / 2 ^ n))) atTop (𝓝 1) := by
  let h (n : ℕ) := π / 2 ^ n
  have hpos (n : ℕ) : 0 < h n := by dsimp [h]; positivity
  have half (n : ℕ) : 2 * h (n + 1) = h n := by dsimp [h]; rw [pow_succ]; ring
  have hs : Tendsto h atTop (𝓝 0) := by
    simpa [h, div_eq_mul_inv, ← inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num)).const_mul π
  have hzero : dyadicSineSeries 0 = 0 := by simp [dyadicSineSeries]
  have hpi : dyadicSineSeries π = 0 := by simpa [hzero] using dyadicSineSeries_add_pi_mul 0 1
  have hsum (n : ℕ) : dyadicSineSeries (h n) / h n = ∑ k ∈ Finset.range n, sinc (h k) := by
    induction n with
    | zero => simp [h, hpi]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih, sinc_of_ne_zero (hpos n).ne']
      have he := two_mul_dyadicSineSeries (h (n + 1))
      rw [half] at he
      rw [← add_div, add_comm (dyadicSineSeries _) _, ← he, ← half n]
      field_simp
  have hc : Tendsto (fun n => sinc (h n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, sinc_zero] using (continuous_sinc.tendsto 0).comp hs
  apply hc.cesaro.congr (fun n => ?_)
  rw [← hsum]
  change _ = dyadicSineSeries (h n) / (n * h n)
  ring

private theorem dyadicSineSeries_not_diff_zero : ¬ DifferentiableAt ℝ dyadicSineSeries 0 := by
  intro h
  let d := deriv dyadicSineSeries 0
  have hS : HasDerivAt dyadicSineSeries d 0 := h.hasDerivAt
  have hscale : HasDerivAt (fun x : ℝ => 2 * x) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
  have h₂ := (show HasDerivAt dyadicSineSeries d (2 * 0) by simpa using hS).comp 0 hscale
  have hsin := (hasDerivAt_sin (2 * 0)).comp 0 hscale
  have heq : (fun x => 2 * dyadicSineSeries x) =
      (sin ∘ (2 * ·)) + (dyadicSineSeries ∘ (2 * ·)) := funext two_mul_dyadicSineSeries
  have h₁ := hS.const_mul 2
  rw [heq] at h₁
  have := h₁.unique (hsin.add h₂)
  simp only [mul_zero, cos_zero, one_mul] at this
  linarith

/-- **Nondifferentiability at dyadic multiples of pi.** The dyadic sine sum has no derivative
at $m\pi/2^j$, for any integer $m$ and natural number $j$.

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/), v6.3, §11.8,
remark after Exercise 11.8.1, p. 205, states nondifferentiability everywhere. This is the
restriction to dyadic multiples of $\pi$. -/
theorem not_differentiableAt_dyadicSineSeries (m : ℤ) (j : ℕ) :
    ¬ DifferentiableAt ℝ dyadicSineSeries (m * π / 2 ^ j) := by
  induction j with
  | zero =>
    simp only [pow_zero, div_one]
    intro h
    have ht := (show DifferentiableAt ℝ dyadicSineSeries (0 + m * π) by simpa using h).comp 0
      (differentiableAt_id.add_const ((m : ℝ) * π))
    exact dyadicSineSeries_not_diff_zero (ht.congr_of_eventuallyEq
      (Eventually.of_forall fun x => (dyadicSineSeries_add_pi_mul x m).symm))
  | succ j ih =>
    intro h
    apply ih
    let z : ℝ := m * π / 2 ^ j
    have hhalf : DifferentiableAt ℝ dyadicSineSeries (z / 2) := by
      simpa [z, pow_succ, div_div] using h
    have hh := hhalf.comp z ((hasDerivAt_id z).div_const (2 : ℝ)).differentiableAt
    apply ((hh.const_mul 2).sub (differentiableAt_sin (x := z))).congr_of_eventuallyEq
    apply Eventually.of_forall
    intro y
    have hdup := two_mul_dyadicSineSeries (y / 2)
    rw [show 2 * (y / 2) = y by ring] at hdup
    change dyadicSineSeries y = 2 * dyadicSineSeries (y / 2) - sin y
    linarith

end Real
