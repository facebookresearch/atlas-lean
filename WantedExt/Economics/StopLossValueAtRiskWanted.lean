/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Actuarial.CappedLossLayer
public import Domains.Economics.Finance.ValueAtRisk
public import MathlibExt.Probability.Quantile
public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Value at risk of the total cost under a stop-loss treaty

The insurer's total cost under a stop-loss treaty with retention `d` and its value at risk
(`valueAtRisk_stopLoss_totalCost`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open Domains.Economics.Actuarial
open MathlibExt.Probability.Finance.ValueAtRisk

namespace WantedExt.Economics

public noncomputable def stopLossPremium {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) (ρ d : ℝ) : ℝ :=
  (1 + ρ) * stopLossTransform μ X d

public noncomputable def stopLossTotalCost {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) (ρ d : ℝ) (ω : Ω) : ℝ :=
  min (X ω) d + stopLossPremium μ X ρ d

/-- Value at risk of the total cost under a stop-loss treaty (Cai-Tan 2007, Proposition 2.1,
formula (2.4)): for aggregate loss `X ≥ 0` with survival `S_X`, retention `d > 0`, loading
`ρ > 0`, premium `δ(d) = (1 + ρ) E[(X - d)_+]` and total cost `T = X ∧ d + δ(d)`, at each
`0 < α < S_X(0)` the value at risk `VaR_T(d, α)` is `d + δ(d)` when `d ≤ S_X^{-1}(α)` and
`S_X^{-1}(α) + δ(d)` otherwise; for fixed `d` it is constant on `(0, S_X(d)]`.
Lean surrogates: `S_X(x)` is `((μ.map X) (Set.Ioi x)).toReal`, `S_X^{-1}(α)` is
`cdfQuantile (μ.map X) (1 - α)`, `VaR_T(d, α)` is `valueAtRisk (μ.map T) (1 - α)`, and
`E[(X - d)_+]` is `stopLossTransform μ X d`. Hypotheses `AEMeasurable`, `Integrable` and
`IsProbabilityMeasure` supply the source's standing finiteness and measurability conditions.
Source: J. Cai and K. S. Tan, "Optimal retention for a stop-loss reinsurance under the VaR
and CTE risk measures", ASTIN Bulletin 37(1):93-112, 2007,
https://doi.org/10.2143/AST.37.1.2020800, equations (2.1)-(2.3) and Proposition 2.1,
formula (2.4). -/
public theorem_wanted valueAtRisk_stopLoss_totalCost {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hX_meas : AEMeasurable X μ)
    (hX_nonneg : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    (hX_int : Integrable X μ)
    (hcont : ContinuousOn (cdf (μ.map X)) (Ioi 0))
    (hinj : Set.InjOn (cdf (μ.map X)) (Ioi 0))
    (d ρ : ℝ) (hd : 0 < d) (hρ : 0 < ρ) :
    (∀ α : ℝ, 0 < α → α < ((μ.map X) (Ioi 0)).toReal →
      valueAtRisk (μ.map (stopLossTotalCost μ X ρ d)) (1 - α) =
        (if d ≤ cdfQuantile (μ.map X) (1 - α)
         then d + stopLossPremium μ X ρ d
         else cdfQuantile (μ.map X) (1 - α) + stopLossPremium μ X ρ d)) ∧
    (∀ α₁ α₂ : ℝ, 0 < α₁ → α₁ < ((μ.map X) (Ioi 0)).toReal →
      α₁ ≤ ((μ.map X) (Ioi d)).toReal → 0 < α₂ → α₂ < ((μ.map X) (Ioi 0)).toReal →
      α₂ ≤ ((μ.map X) (Ioi d)).toReal →
      valueAtRisk (μ.map (stopLossTotalCost μ X ρ d)) (1 - α₁) =
        valueAtRisk (μ.map (stopLossTotalCost μ X ρ d)) (1 - α₂))

end WantedExt.Economics
