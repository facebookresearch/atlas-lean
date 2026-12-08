/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Static 3,500 kcal per pound rule -/

@[expose] public section

namespace WantedExt.Biology.Static3500KcalPerPoundRuleWanted

open MeasureTheory

/-- The 3,500 kcal rule estimate of body weight in pounds after `t` days, starting from `W0`
pounds, given the energy balance `dEB` (energy intake minus energy expenditure) in kcal per
day: `W0 + (∫ s in 0..t, dEB s) / 3500`. Each 3,500 kcal of cumulative deficit counts as
one pound of body weight lost, and each 3,500 kcal of surplus as one pound gained. The
3,500 kcal in the denominator is the textbook figure for 1 lb of adipose tissue, used here
as an estimate for 1 lb of body-weight change; the two are not the same, because body
weight lost is not only adipose tissue. The integral is meaningful only when `dEB` is
interval-integrable from `0` to `t` (`IntervalIntegrable dEB volume 0 t`); otherwise Lean's
totalized integral returns zero.

Source: K. D. Hall and C. C. Chow, "Why is the 3500 kcal per pound weight loss rule
wrong?", International Journal of Obesity 37(12) (2013),
https://doi.org/10.1038/ijo.2013.112 (the integral of the energy balance is the cumulative
deficit).

Source: K. D. Hall, "What is the required energy deficit per unit weight loss?",
International Journal of Obesity 32(3) (2008), https://doi.org/10.1038/sj.ijo.0803720
(3,500 kcal per pound of weight loss).

Source: E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, Lippincott Illustrated
Reviews: Biochemistry, 9th ed., Wolters Kluwer, 2025, Chapter 26, "Obesity", Section VII.A,
"Caloric restriction" (1 lb of adipose tissue holds about 3,500 kcal). -/
noncomputable def weightRule (W0 : ℝ) (dEB : ℝ → ℝ) (t : ℝ) : ℝ :=
  W0 + (∫ s in (0 : ℝ)..t, dEB s) / 3500

/-- The static 3,500 kcal rule: the estimate when the energy balance is held at its starting
value `dEB0` kcal per day for all `s`, giving `W0 + dEB0 * t / 3500` pounds after `t` days.
Hall and Chow (2013) write this as `W(t) = W0 + ΔEB × t / 3500`. -/
noncomputable def staticWeight (W0 dEB0 : ℝ) (t : ℝ) : ℝ :=
  W0 + dEB0 * t / 3500

/-- **Integral and static forms of the 3,500 kcal rule, with no plateau under a deficit.**
For an interval-integrable energy balance `dEB`, the general estimate `weightRule` is `W0`
plus the cumulative balance over `0..t` divided by 3,500 (first conjunct). With the energy
balance held at its starting value `dEB0`, the integral estimate is the straight line
`staticWeight` (second conjunct), which changes by the same amount `dEB0 / 3500` pounds every
day (third conjunct). Under a constant deficit `dEB0 < 0` it falls every day with no plateau:
the weight tends to `-∞` as `t → ∞` (fourth conjunct), so the rule can only be read over a
limited time.

Source: K. D. Hall and C. C. Chow, "Why is the 3500 kcal per pound weight loss rule
wrong?", International Journal of Obesity 37(12) (2013),
https://doi.org/10.1038/ijo.2013.112.

Source: K. D. Hall, "What is the required energy deficit per unit weight loss?",
International Journal of Obesity 32(3) (2008), https://doi.org/10.1038/sj.ijo.0803720. -/
public theorem_wanted staticWeight_rule_properties {W0 dEB0 : ℝ} :
    (∀ dEB : ℝ → ℝ, ∀ t : ℝ, IntervalIntegrable dEB volume 0 t →
      weightRule W0 dEB t = W0 + (∫ s in (0 : ℝ)..t, dEB s) / 3500) ∧
    (∀ t : ℝ, weightRule W0 (fun _ => dEB0) t = staticWeight W0 dEB0 t) ∧
    (∀ t : ℝ, staticWeight W0 dEB0 (t + 1) - staticWeight W0 dEB0 t = dEB0 / 3500) ∧
    (dEB0 < 0 → Filter.Tendsto (staticWeight W0 dEB0) Filter.atTop Filter.atBot)

end WantedExt.Biology.Static3500KcalPerPoundRuleWanted
