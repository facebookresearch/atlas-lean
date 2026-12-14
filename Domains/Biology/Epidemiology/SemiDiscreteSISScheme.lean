/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.NNReal.Defs

/-!
# The semi-discrete exponential scheme for the stochastic SIS model

In the stochastic SIS model of Gray et al. (population size `K`, contact rate `β`, birth rate `b`,
recovery rate `γ`, noise intensity `σ`), the transformed variable `ẑ = I / (K - I)` solves an SDE
with the frozen coefficient `φ` (`sisPhi`), and freezing `φ` at the left endpoint of each step and
solving the resulting linear SDE exactly gives the explicit scheme `X̂` (`schemeX`) on the grid
`t_n = n Δ` (`gridPt`), transformed back to the infectives by `Ŷ_n = K X̂_n / (1 + X̂_n)`
(`schemeY`).

Source: Y. Kiouvrekis and I. S. Stamatiou, "Domain preserving and strongly converging explicit
scheme for the stochastic SIS epidemic model", Journal of Computational and Applied Mathematics 456
(2025), 116219, https://doi.org/10.1016/j.cam.2024.116219; preprint arXiv:2307.14404 (2023),
Introduction and Section 1, https://doi.org/10.48550/arXiv.2307.14404.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted

open scoped NNReal

/-- `η = β - b - γ`: the linear growth rate of infectives in the stochastic SIS model with
contact rate `β`, birth rate `b` and recovery rate `γ`. -/
noncomputable def sisEta (β b γ : ℝ) : ℝ := β - b - γ

/-- `φ(x) = η - (b + γ) x + σ^2 K^2 x / (1 + x)`: the frozen coefficient of the
semi-discrete exponential scheme, from the transformed SDE
`dẑ_t = ẑ_t φ(ẑ_t) dt + σK ẑ_t dW_t`. -/
noncomputable def sisPhi (K β b γ σ : ℝ) (x : ℝ) : ℝ :=
  sisEta β b γ - (b + γ) * x + σ ^ 2 * K ^ 2 * x / (1 + x)

/-- The grid point `t_n = n * Δ` as a nonnegative time. -/
noncomputable def gridPt (Δ : ℝ≥0) (n : ℕ) : ℝ≥0 := (n : ℝ≥0) * Δ

/-- The semi-discrete exponential scheme `X̂` for the transformed variable `ẑ = I / (K - I)`:
`X̂_0 = I_0 / (K - I_0)` and
`X̂_{n+1} = X̂_n exp{(φ(X̂_n) - σ^2 K^2 / 2) Δ + σK (W_{t_{n+1}} - W_{t_n})}`,
driven by the same Wiener process `B` as the SIS equation. -/
noncomputable def schemeX {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (K β b γ σ I₀ : ℝ) (Δ : ℝ≥0) : ℕ → Ω → ℝ
  | 0, _ => I₀ / (K - I₀)
  | n + 1, ω => schemeX B K β b γ σ I₀ Δ n ω * Real.exp
      ((sisPhi K β b γ σ (schemeX B K β b γ σ I₀ Δ n ω) - σ ^ 2 * K ^ 2 / 2) * (Δ : ℝ)
        + σ * K * (B (gridPt Δ (n + 1)) ω - B (gridPt Δ n) ω))

/-- The back-transform `Ŷ_n = K X̂_n / (1 + X̂_n)` approximating the infectives `I_{t_n}`. -/
noncomputable def schemeY {Ω : Type*} (K : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  K * X n ω / (1 + X n ω)

end WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted
