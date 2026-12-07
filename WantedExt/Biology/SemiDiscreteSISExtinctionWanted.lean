/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SemiDiscreteSISExtinctionWanted

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal
open WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted (schemeX schemeY)

/-- **Almost-sure exponential extinction of the semi-discrete stochastic SIS scheme.**
With the source's parameter conditions `K, β, γ, σ > 0`, `b ≥ 0` and `I₀ ∈ (0, K)`, assume
the stochastic reproduction number is below one, `σ² ≤ β / K²`, and `σ² K² ≤ b + γ`.
For every fixed step size `0 < Δ < 1`, almost surely
`limsup_{n → ∞} log Ŷ_n / (n Δ) ≤ β - b - γ - σ² K² / 2 < 0`, where
`Ŷ_n = schemeY K (schemeX B K β b γ σ I₀ Δ) n`.
The limsup bound is expressed by eventual bounds for every positive `ε`, allowing limsup
equal to negative infinity. Since `Δ > 0`, `n → ∞` is equivalent to `n Δ → ∞`.
For the scaled incidence `β I² / K`, the deterministic reproduction number is
`β / (b + γ)`; this corrects the extra factor `K` in the source's reproduction-number formula.
The rate agrees with the exact-process bound quoted from Gray et al. in Theorem 2.

Source: Y. Kiouvrekis and I. S. Stamatiou, "Domain preserving and strongly converging
explicit scheme for the stochastic SIS epidemic model", Journal of Computational and Applied
Mathematics 456 (2025), 116219, https://doi.org/10.1016/j.cam.2024.116219; preprint
arXiv:2307.14404, Theorem 3 (proved in Section 3), https://doi.org/10.48550/arXiv.2307.14404. -/
theorem_wanted exponential_extinction {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (K β b γ σ I₀ : ℝ)
    (hK : 0 < K) (hβ : 0 < β) (hγ : 0 < γ) (hb : 0 ≤ b) (hσ : 0 < σ)
    (hI₀ : I₀ ∈ Set.Ioo 0 K)
    (hRS : β / (b + γ) - σ ^ 2 * K ^ 2 / (2 * (b + γ)) < 1)
    (hσβ : σ ^ 2 ≤ β / K ^ 2) (hσbg : σ ^ 2 * K ^ 2 ≤ b + γ)
    (Δ : ℝ≥0) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) :
    (∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      Real.log (schemeY K (schemeX B K β b γ σ I₀ Δ) n ω) /
          ((n : ℝ) * (Δ : ℝ)) ≤ β - b - γ - σ ^ 2 * K ^ 2 / 2 + ε) ∧
    β - b - γ - σ ^ 2 * K ^ 2 / 2 < 0

end WantedExt.Biology.Epidemiology.SemiDiscreteSISExtinctionWanted
