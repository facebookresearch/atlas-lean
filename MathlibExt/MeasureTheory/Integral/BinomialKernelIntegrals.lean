/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Two binomial kernels sampling a right limit

On the expanding intervals $(0,n]$, both binomial weights approach the same exponential
kernel. Even the reciprocal weight admits an integrable bound independent of the interval.
-/

public section

open MeasureTheory Filter Set Real
open scoped Topology

namespace MeasureTheory

private lemma reciprocal_weight_bound {n : ℕ} {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) n) :
    ((1 + x / n) ^ n)⁻¹ ≤ exp (-(x / 2)) := by
  have hn : 0 < (n : ℝ) := hx.1.trans_le hx.2
  let u := x / n
  have h0 : 0 ≤ u := div_nonneg hx.1.le hn.le
  have h1 : u ≤ 1 := (div_le_one hn).mpr hx.2
  have hb : (1 + u)⁻¹ ≤ 1 - u / 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith : 0 < 1 + u)]
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  have he : u / 2 = (x / 2) / n := by dsimp [u]; ring
  calc ((1 + x / n) ^ n)⁻¹ = ((1 + u)⁻¹) ^ n := (inv_pow _ _).symm
       _ ≤ (1 - u / 2) ^ n := pow_le_pow_left₀ (by positivity) hb _
       _ ≤ _ := he ▸ one_sub_div_pow_le_exp_neg (n := n) (t := x / 2) (by linarith [hx.1, hx.2])

private lemma weighted_kernel_limit {K : ℕ → ℝ → ℝ} (hm : ∀ n, Measurable (K n))
    (hd : ∀ (n : ℕ) (x : ℝ), x ∈ Ioc (0 : ℝ) n → |K n x| ≤ exp (-(x / 2)))
    (hk : ∀ x > 0, Tendsto (fun n ↦ K n x) atTop (𝓝 (exp (-x))))
    {g : ℝ → ℝ} {L M : ℝ} (hg : Measurable g) (hb : ∀ y ∈ Ioc (0 : ℝ) 1, |g y| ≤ M)
    (hlim : Tendsto g (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ ∫ x in (0 : ℝ)..n, K n x * g (x / n)) atTop (𝓝 L) := by
  let F (n : ℕ) := (Iic (n : ℝ)).indicator (fun x ↦ K n x * g (x / n))
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb 1 ⟨zero_lt_one, le_rfl⟩)
  have hi : IntegrableOn (fun x : ℝ ↦ M * exp (-(x / 2))) (Ioi 0) := by
    have he (x : ℝ) : -(x / 2) = -(1 / 2 : ℝ) * x := by ring
    have H := (integrableOn_exp_mul_Ioi (a := -(1 / 2)) (by norm_num) 0).const_mul M
    exact H.congr (Eventually.of_forall fun x ↦ by dsimp; rw [he x])
  have hmF (n : ℕ) : Measurable (F n) :=
    ((hm n).mul (hg.comp (measurable_id.div_const _))).indicator measurableSet_Iic
  have H := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := F) (f := fun x ↦ exp (-x) * L) _ (fun n ↦ (hmF n).aestronglyMeasurable)
    hi (fun n ↦ ?_) ?_
  · simpa only [F, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
      intervalIntegral.integral_of_le (Nat.cast_nonneg _), integral_mul_const,
      integral_exp_neg_Ioi_zero, one_mul] using H
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    by_cases hxn : x ≤ (n : ℝ)
    · have hn : 0 < (n : ℝ) := (mem_Ioi.mp hx).trans_le hxn
      rw [show F n x = K n x * g (x / n) from indicator_of_mem hxn _, norm_mul, Real.norm_eq_abs,
        Real.norm_eq_abs, mul_comm M]
      exact mul_le_mul (hd n x ⟨hx, hxn⟩) (hb _ ⟨div_pos hx hn, (div_le_one hn).mpr hxn⟩)
        (abs_nonneg _) (exp_pos _).le
    · rw [show F n x = 0 from indicator_of_notMem hxn _, norm_zero]
      exact mul_nonneg hM (exp_pos _).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have ht : Tendsto (fun n : ℕ ↦ x / n) atTop (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨tendsto_const_div_atTop_nhds_zero_nat x, ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn using div_pos hx (by exact_mod_cast hn)
    apply ((hk x hx).mul (hlim.comp ht)).congr'
    filter_upwards [eventually_ge_atTop ⌈x⌉₊] with n hn
    exact (indicator_of_mem (s := Iic (n : ℝ)) (a := x) (Nat.ceil_le.mp hn)
      (fun y ↦ K n y * g (y / n))).symm

/-- **Two binomial averages recover a bounded measurable test's right limit at zero.**
Let $g:\mathbb R\to\mathbb R$ be measurable and bounded on $(0,1]$, with right limit $L$ at
zero. Both integrals of $g(x/n)$ on $[0,n]$, with weights $(1+x/n)^{-n}$ and $(1-x/n)^n$,
converge to $L$ as the integer $n$ tends to infinity. No value of $g(0)$ is prescribed.

Source: derived here. Each limit for the logarithmic cosine test is posed as an exercise in
Richard F. Bass, *Real Analysis for Graduate Students*, version 5.0, §7.5, Exercises 7.13–7.14,
p. 65, https://bass.math.uconn.edu/. -/
theorem binomial_kernel_integrals_tendsto_right_limit {g : ℝ → ℝ} {L M : ℝ} (hg : Measurable g)
    (hb : ∀ y ∈ Ioc (0 : ℝ) 1, |g y| ≤ M) (hlim : Tendsto g (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ ∫ x in (0 : ℝ)..n, ((1 + x / n) ^ n)⁻¹ * g (x / n)) atTop (𝓝 L) ∧
      Tendsto (fun n : ℕ ↦ ∫ x in (0 : ℝ)..n, (1 - x / n) ^ n * g (x / n)) atTop (𝓝 L) := by
  constructor
  · apply weighted_kernel_limit (K := fun n x ↦ ((1 + x / n) ^ n)⁻¹) (fun n ↦ by fun_prop)
      _ _ hg hb hlim
    · intro n x hx
      rw [abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (by positivity [hx.1.le]) _))]
      exact reciprocal_weight_bound hx
    · intro x _
      simpa only [exp_neg] using (tendsto_one_add_div_pow_exp x).inv₀ (exp_pos _).ne'
  · apply weighted_kernel_limit (K := fun n x ↦ (1 - x / n) ^ n) (fun n ↦ by fun_prop)
      _ _ hg hb hlim
    · intro n x hx
      have hn := hx.1.trans_le hx.2
      rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ((div_le_one hn).mpr hx.2)) _)]
      exact (one_sub_div_pow_le_exp_neg hx.2).trans (exp_le_exp.mpr (by linarith [hx.1]))
    · intro x _
      simpa only [neg_div, ← sub_eq_add_neg] using tendsto_one_add_div_pow_exp (-x)

/-- **Both expanding-interval binomial integrals of the logarithmic cosine test tend to log three.**
On $[0,n]$ multiply $\log(2+\cos(x/n))$ first by $(1+x/n)^{-n}$ and then, in a second
integral, by $(1-x/n)^n$. The limits of these two integrals as $n\to\infty$ are both $\log 3$.

Source: each limit is posed as an exercise in Richard F. Bass, *Real Analysis for Graduate
Students*, version 5.0, §7.5, Exercises 7.13–7.14, p. 65, https://bass.math.uconn.edu/.
The common value is computed here. -/
theorem binomial_kernel_integrals_log_two_add_cos :
    Tendsto (fun n : ℕ ↦ ∫ x in (0 : ℝ)..n,
      ((1 + x / n) ^ n)⁻¹ * log (2 + cos (x / n))) atTop (𝓝 (log 3)) ∧
    Tendsto (fun n : ℕ ↦ ∫ x in (0 : ℝ)..n,
      (1 - x / n) ^ n * log (2 + cos (x / n))) atTop (𝓝 (log 3)) := by
  let g (y : ℝ) := log (2 + cos y)
  have hc : Continuous g := (continuous_const.add continuous_cos).log fun x ↦ by
    change 2 + cos x ≠ 0
    linarith [neg_one_le_cos x]
  apply binomial_kernel_integrals_tendsto_right_limit hc.measurable (M := log 3)
  · intro y _
    rw [abs_of_nonneg (log_nonneg (by linarith [neg_one_le_cos y]))]
    exact log_le_log (by linarith [neg_one_le_cos y]) (by linarith [cos_le_one y])
  · have he : g 0 = log 3 := by norm_num [g]
    rw [← he]
    exact (hc.continuousAt (x := 0)).continuousWithinAt

end MeasureTheory
