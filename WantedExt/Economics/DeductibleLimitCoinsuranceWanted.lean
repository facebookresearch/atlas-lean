/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Deductible, limit and coinsurance as a capped call spread

The ceded loss of a reinsurance layer, its bounds and retained loss,
and its expectation via the stop-loss transform.
-/

@[expose] public section

namespace WantedExt.Economics.DeductibleLimitCoinsurance

open MeasureTheory

/-- The loss ceded to the layer at loss `s`: apply the deductible `d`, cap the excess
at the limit `L`, then cede a coinsurance share `ρ` of that layer. -/
def cededLoss (d L ρ s : ℝ) : ℝ :=
  ρ * min (s - d)⁺ L

/-- The part of the loss not ceded to the layer. -/
def retainedLoss (d L ρ s : ℝ) : ℝ :=
  s - cededLoss d L ρ s

/-- The stop-loss transform of `S` at retention `t`: the integral of the excess `(S - t)⁺`.
For an integrable loss under a probability measure, this is the expected excess loss
over `t`. -/
noncomputable def stopLossTransform {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, (S ω - t)⁺ ∂μ

/-- **Deductible, limit and coinsurance as a capped call spread**: let `S ≥ 0` be an
aggregate loss, `d ≥ 0` a deductible, `L > 0` a limit and `ρ ∈ [0, 1]` a coinsurance
share. The ceded loss `X = ρ * min ((S - d)⁺) L` equals
`ρ * ((S - d)⁺ - (S - d - L)⁺)`, a long call at `d` and a short call at `d + L`,
scaled by `ρ`. Then `0 ≤ X ≤ min (S, ρ * L)`; the retained loss `S - X` is
nonnegative and retained plus ceded equals `S`. If `S` is integrable,
`𝔼 X = ρ * (π d - π (d + L))` with the stop-loss transform `π t = 𝔼 (S - t)⁺`.

Expectation is over a probability measure (the source's setting); `S ≥ 0` is taken
pointwise.

Source: R. Kaas, M. Goovaerts, J. Dhaene and M. Denuit, *Modern Actuarial Risk
Theory*, 2nd ed., Springer, 2008, Chapter 1 (reinsurance and stop-loss premiums). -/
public theorem_wanted cededLoss_cappedCallSpread
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Ω → ℝ) (d L ρ : ℝ)
    (hd : 0 ≤ d) (hL : 0 < L) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hS : ∀ ω, 0 ≤ S ω) :
    (∀ ω, cededLoss d L ρ (S ω) = ρ * min (S ω - d)⁺ L ∧
      cededLoss d L ρ (S ω) = ρ * ((S ω - d)⁺ - (S ω - d - L)⁺))
    ∧ (∀ ω, 0 ≤ cededLoss d L ρ (S ω) ∧
      cededLoss d L ρ (S ω) ≤ min (S ω) (ρ * L))
    ∧ (∀ ω, 0 ≤ retainedLoss d L ρ (S ω) ∧
      retainedLoss d L ρ (S ω) + cededLoss d L ρ (S ω) = S ω)
    ∧ (Integrable S μ →
      ∫ ω, cededLoss d L ρ (S ω) ∂μ =
        ρ * (stopLossTransform μ S d - stopLossTransform μ S (d + L)))

end WantedExt.Economics.DeductibleLimitCoinsurance
