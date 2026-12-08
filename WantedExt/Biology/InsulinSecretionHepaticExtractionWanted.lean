/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

namespace WantedExt.Biology.InsulinSecretionHepaticExtractionWanted

/-- The coupled minimal models of pancreatic insulin secretion and posthepatic delivery,
characterized by their differential equations, initial conditions, absolute rates, hepatic
extraction and basal, first-phase and second-phase responsivities.

`CP₁`, `CP₂` and `I` are concentrations above their end-test basal values; `G` is measured
glucose and `U` is exogenous insulin input. `C₁b`, `I_b` and `G_b` are basal concentrations,
`V_C` and `V_I` are compartment volumes, and `ΔG` is the maximum glucose increment.
The delivery subsystem has independent parameters and the same real threshold `h`.
Only the secretion initial pool `X₀` is required to be nonnegative.

All time-dependent conditions are restricted to nonnegative time. Derivatives are taken
within `Set.Ici 0`, giving right derivatives at zero without constraining negative-time
extensions. Extraction is specified only where `ISR t > 0`.
The returned proposition is characterized by these conditions; no solution construction or
parameter-identification procedure is asserted.

Source: G. Toffolo, M. Campioni, R. Basu, R. A. Rizza and C. Cobelli,
"A minimal model of insulin secretion and kinetics to assess hepatic insulin extraction",
American Journal of Physiology-Endocrinology and Metabolism 290(1) (2006), E169–E176,
Methods, equations (1)–(17), https://doi.org/10.1152/ajpendo.00473.2004. -/
def_wanted minimalInsulinSecretionHepaticExtraction
    (k₀₁ k₂₁ k₁₂ m α β n m_IDR α_IDR β_IDR h X₀ X₀_IDR : ℝ)
    (C₁b V_C V_I I_b G_b ΔG : ℝ)
    (hk₀₁ : 0 < k₀₁) (hk₂₁ : 0 < k₂₁) (hk₁₂ : 0 < k₁₂)
    (hm : 0 < m) (hα : 0 < α) (hβ : 0 < β) (hn : 0 < n)
    (hm_IDR : 0 < m_IDR) (hα_IDR : 0 < α_IDR) (hβ_IDR : 0 < β_IDR)
    (hC₁b : 0 < C₁b) (hV_C : 0 < V_C) (hV_I : 0 < V_I)
    (hI_b : 0 < I_b) (hG_b : 0 < G_b) (hΔG : 0 < ΔG) (hX₀ : 0 ≤ X₀)
    (G U CP₁ CP₂ X Y I X_IDR Y_IDR isr idr ISR IDR HE : ℝ → ℝ)
    (hG : ∀ t : ℝ, 0 ≤ t → h ≤ G t)
    (Φ_b Φ_b_IDR HE_b Φ₁ Φ₂ Φ₁_IDR Φ₂_IDR : ℝ) :
    { isModel : Prop // isModel ↔
      (∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt CP₁
          (-(k₀₁ + k₂₁) * CP₁ t + k₁₂ * CP₂ t + isr t) (Set.Ici 0) t) ∧
      (∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt CP₂ (k₂₁ * CP₁ t - k₁₂ * CP₂ t) (Set.Ici 0) t) ∧
      CP₁ 0 = 0 ∧ CP₂ 0 = 0 ∧
      (∀ t : ℝ, 0 ≤ t → isr t = m * X t) ∧
      (∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt X (-m * X t + Y t) (Set.Ici 0) t) ∧
      X 0 = X₀ ∧
      (∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt Y (-α * (Y t - β * (G t - h))) (Set.Ici 0) t) ∧
      Y 0 = 0 ∧
      (∀ t : ℝ, 0 ≤ t → ISR t = (k₀₁ * C₁b + m * X t) * V_C) ∧
      (∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt I (-n * I t + idr t + U t / V_I) (Set.Ici 0) t) ∧
      I 0 = 0 ∧
      (∀ t : ℝ, 0 ≤ t → idr t = m_IDR * X_IDR t) ∧
      (∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt X_IDR (-m_IDR * X_IDR t + Y_IDR t) (Set.Ici 0) t) ∧
      X_IDR 0 = X₀_IDR ∧
      (∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt Y_IDR
          (-α_IDR * (Y_IDR t - β_IDR * (G t - h))) (Set.Ici 0) t) ∧
      Y_IDR 0 = 0 ∧
      (∀ t : ℝ, 0 ≤ t → IDR t = (n * I_b + idr t) * V_I) ∧
      (∀ t : ℝ, 0 ≤ t → 0 < ISR t →
        HE t = (ISR t - IDR t) / ISR t ∧ HE t = 1 - IDR t / ISR t) ∧
      Φ_b = k₀₁ * C₁b / G_b ∧ Φ_b_IDR = n * I_b / G_b ∧
      HE_b = 1 - (Φ_b_IDR * V_I) / (Φ_b * V_C) ∧
      Φ₁ = X₀ / ΔG ∧ Φ₂ = β ∧ Φ₁_IDR = X₀_IDR / ΔG ∧ Φ₂_IDR = β_IDR }

end WantedExt.Biology.InsulinSecretionHepaticExtractionWanted
