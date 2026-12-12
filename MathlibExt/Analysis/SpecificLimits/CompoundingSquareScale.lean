/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
import MathlibExt.Analysis.ScalarCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Relative error in the compound exponential limit -/

public section

open Filter
open scoped Topology

namespace Real

-- Fill the removable singularity to allow sequences that take the value zero infinitely often.
private noncomputable def logCost (x : ℝ) : ℝ :=
  if x = 0 then 1 / 2 else (x - log (1 + x)) / x ^ 2

private lemma mul_logCost (x : ℝ) : x ^ 2 * logCost x = x - log (1 + x) := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [logCost, hx, mul_div_cancel₀ _ (pow_ne_zero 2 hx)]

private lemma logCost_limit : Tendsto logCost (𝓝 0) (𝓝 (1 / 2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  refine Metric.eventually_nhds_iff.mpr ⟨min ε (1 / 2), lt_min hε (by norm_num), ?_⟩
  intro x hx
  rw [Real.dist_eq, sub_zero, lt_min_iff] at hx
  rw [Real.dist_eq]
  by_cases he : x = 0
  · simpa [he, logCost] using hε
  · have hid : logCost x - 1 / 2 = -(log (1 + x) - (x - x ^ 2 / 2)) / x ^ 2 := by
      rw [logCost, ite_eq_right he]; field_simp; ring
    rw [hid, abs_div, abs_neg, abs_pow]
    refine lt_of_le_of_lt ((div_le_iff₀ (pow_pos (abs_pos.mpr he) 2)).mpr ?_) hx.1
    exact (ScalarCalculus.abs_log_one_add_sub_quadratic_le hx.2.le).trans_eq (by ring)

private lemma compounding_eq_exp {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    (fun n : ℕ => (1 + u n) ^ n / exp (n * u n)) =ᶠ[atTop]
      fun n => exp (-(n * u n ^ 2 * logCost (u n))) := by
  filter_upwards [hu.eventually_const_lt (by norm_num : (-1 : ℝ) < 0)] with n hn
  have hp : 0 < 1 + u n := by linarith
  rw [mul_assoc, mul_logCost, show -((n : ℝ) * (u n - log (1 + u n))) =
    n * log (1 + u n) - n * u n by ring, exp_sub, exp_nat_mul (log (1 + u n)) n, exp_log hp]

/-- **Finite relative limits of compound exponentials.** Let $u_n$ be a real sequence tending
to zero and $L$ a real number. The ratio $(1+u_n)^n/\exp(nu_n)$ tends to $\exp(-L/2)$ if and
only if $n u_n^2$ tends to $L$. The signs of the increments need not stabilize.

Source: proved here. Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/), v6.3, §5.4,
Exercise 5.4.5, p. 212, asks for the exponential limit with $u_n=x/n$ for fixed real $x$ and
suggests taking logarithms. The variable-increment criterion and correction factor are derived here.
-/
theorem tendsto_compounding_ratio_iff {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) (L : ℝ) :
    Tendsto (fun n : ℕ => (1 + u n) ^ n / exp (n * u n)) atTop (𝓝 (exp (-L / 2))) ↔
      Tendsto (fun n : ℕ => n * u n ^ 2) atTop (𝓝 L) := by
  rw [tendsto_congr' (compounding_eq_exp hu)]
  have hc := logCost_limit.comp hu
  have hn := hc.eventually_ne (by norm_num : (1 / 2 : ℝ) ≠ 0)
  constructor
  · intro h
    have hs : Tendsto (fun n : ℕ => n * u n ^ 2 * logCost (u n)) atTop (𝓝 (L / 2)) := by
      simpa [Function.comp_def, div_eq_mul_inv] using
        ((continuousAt_log (exp_ne_zero _)).tendsto.comp h).neg
    have hdiv := hs.div hc (by norm_num : (1 / 2 : ℝ) ≠ 0)
    have hrem : (fun n : ℕ => n * u n ^ 2 * logCost (u n) / logCost (u n)) =ᶠ[atTop]
        fun n : ℕ => n * u n ^ 2 := hn.mono fun n hne => mul_div_cancel_right₀ _ hne
    simpa using hdiv.congr' hrem
  · intro hs
    simpa [Function.comp_def, div_eq_mul_inv] using
      (Real.continuous_exp.tendsto _).comp (hs.mul hc).neg

/-- **When the compound exponential ratio vanishes.** For a real sequence $u_n\to0$, the
ratio $(1+u_n)^n/\exp(nu_n)$ tends to zero exactly when $n u_n^2$ tends to positive infinity.

Source: proved here. Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/), v6.3, §5.4,
Exercise 5.4.5, p. 212, treats a fixed numerator and hints at taking logarithms; it does not
state the vanishing criterion for variable increments. -/
theorem tendsto_compounding_ratio_zero_iff {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (1 + u n) ^ n / exp (n * u n)) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ => n * u n ^ 2) atTop atTop := by
  rw [tendsto_congr' (compounding_eq_exp hu)]
  have hc := logCost_limit.comp hu
  have hn := hc.eventually_ne (by norm_num : (1 / 2 : ℝ) ≠ 0)
  constructor
  · intro h
    have hpos : Tendsto (fun n : ℕ => exp (-(n * u n ^ 2 * logCost (u n)))) atTop
        (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨h, Eventually.of_forall fun _ => exp_pos _⟩
    have hs : Tendsto (fun n : ℕ => n * u n ^ 2 * logCost (u n)) atTop atTop := by
      simpa [Function.comp_def] using
        tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp hpos)
    have hi := hc.inv₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)
    apply (hs.atTop_mul_pos (by norm_num : 0 < (1 / 2 : ℝ)⁻¹) hi).congr'
    filter_upwards [hn] with n hne
    change logCost (u n) ≠ 0 at hne
    simp [mul_assoc, hne]
  · intro hs
    exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hs.atTop_mul_pos (by norm_num : 0 < (1 / 2 : ℝ)) hc))

end Real
