/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.CDF
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# On-the-job search with a given wage distribution
-/

@[expose] public section

namespace WantedExt.Economics.OnTheJobSearchWanted

open MeasureTheory Set Function

/-- **On-the-job search with a given wage distribution.** For `v, r, s, λ > 0` and `z < x`, wanted
construction of employment values `E`, unemployment value `U`, and filled-job values `J` such that,
for every `w ∈ [wMin, wMax]`, `r E(w) = w + s (U - E(w)) + λ ∫ max (E(w') - E(w)) 0 dμ(w')` and `r
J(w) = x - w - (s + λ (1 - F(w⁻))) J(w)`, and `r U = z + λ ∫ max (E(w') - U) 0 dμ(w')`, where
`F(w⁻)` is `leftLim F w`. Workers have mass one; firms have Lebesgue mass `v` and wage schedule `W`.
The wage law `μ` is the pushforward of normalized Lebesgue measure on `[0, v]`, and `F` is its CDF.
Thus contacts sample firms uniformly, independently of their wage and employment size.

The equations describe continuous time, risk-neutral, infinitely lived workers and firms:
`r` is the discount rate, `s` the exogenous separation rate, `λ` the contact rate for both
employed and unemployed workers, `x` output per employee, and `z` unemployment flow income.
Strict increase of `E` on the wage interval makes higher wages better jobs. Workers switch
also at equal wages: their gain is zero, but the firm's departure rate uses `leftLim F w`,
identified explicitly with the fraction paying strictly less than `w`.

Measurability of `W`, bounds `wMin ≤ wMax` with `μ` concentrated on `[wMin, wMax]`, and
integrability of the value and gain functions make the distribution and expectations well-defined.
Integrability is required of the returned values. Integration over the full supported law preserves
endpoint atoms; no atomlessness or continuity of the wage distribution is assumed.

Source: R. Shimer, "On-the-job search and strategic bargaining", *European Economic Review*
50(4):811–830 (2006), Section 2.1, equations (1)–(2) and (4),
https://doi.org/10.1016/j.euroecorev.2006.01.008.
-/
public def_wanted onTheJobSearchValues
    (v r s lam x z wMin wMax : ℝ)
    (_hv : 0 < v) (_hr : 0 < r) (_hs : 0 < s) (_hContact : 0 < lam)
    (_hz : z < x) (_hBounds : wMin ≤ wMax)
    (W : ℝ → ℝ) (_hW : Measurable W)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (_hWageLaw : μ = (ProbabilityTheory.cond volume (Icc 0 v)).map W)
    (_hSupport : μ (Icc wMin wMax)ᶜ = 0)
    (F : StieltjesFunction ℝ) (_hF : F = ProbabilityTheory.cdf μ) :
    Σ E : ℝ → ℝ, Σ U : ℝ, {J : ℝ → ℝ //
      Integrable E μ ∧ Integrable J μ ∧
      StrictMonoOn E (Icc wMin wMax) ∧
      (∀ w ∈ Icc wMin wMax, Integrable (fun w' => max (E w' - E w) 0) μ) ∧
      Integrable (fun w' => max (E w' - U) 0) μ ∧
      (∀ w : ℝ, leftLim F w = μ.real (Iio w)) ∧
      (∀ w ∈ Icc wMin wMax,
        r * E w = w + s * (U - E w) + lam * ∫ w', max (E w' - E w) 0 ∂μ) ∧
      (r * U = z + lam * ∫ w', max (E w' - U) 0 ∂μ) ∧
      (∀ w ∈ Icc wMin wMax,
        r * J w = x - w - (s + lam * (1 - leftLim F w)) * J w)}

end WantedExt.Economics.OnTheJobSearchWanted
