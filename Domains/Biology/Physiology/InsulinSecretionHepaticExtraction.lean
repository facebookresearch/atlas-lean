/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Minimal models of insulin secretion and hepatic insulin extraction

The coupled C-peptide and insulin minimal models of Toffolo et al. (2006), Methods,
Eqs. (1)–(17), as a predicate on their parameters, trajectories and derived indices.

## References

* G. Toffolo, M. Campioni, R. Basu, R. A. Rizza and C. Cobelli, "A minimal model of insulin
  secretion and kinetics to assess hepatic insulin extraction", American Journal of
  Physiology-Endocrinology and Metabolism 290(1) (2006), E169–E176.
-/

@[expose] public section

namespace Domains.Biology.Physiology.InsulinSecretionHepaticExtraction

/-- **Minimal models of insulin secretion and hepatic insulin extraction.** The parameters,
trajectories and indices satisfy all of the following, with every time-dependent condition for
`t ≥ 0` only and every derivative taken within `Set.Ici 0` (a right derivative at `0`):
* `k₀₁, k₂₁, k₁₂, m, α, β, n, m_IDR, α_IDR, β_IDR, C₁b, V_C, V_I, I_b, G_b, ΔG > 0` and
  `X₀ ≥ 0`;
* `G t ≥ h`;
* `CP₁' = -(k₀₁ + k₂₁) * CP₁ + k₁₂ * CP₂ + isr`, `CP₂' = k₂₁ * CP₁ - k₁₂ * CP₂`,
  `CP₁ 0 = 0`, `CP₂ 0 = 0`;
* `isr = m * X`, `X' = -m * X + Y`, `X 0 = X₀`, `Y' = -α * (Y - β * (G - h))`, `Y 0 = 0`;
* `ISR = (k₀₁ * C₁b + m * X) * V_C`;
* `I' = -n * I + idr + U / V_I`, `I 0 = 0`;
* `idr = m_IDR * X_IDR`, `X_IDR' = -m_IDR * X_IDR + Y_IDR`, `X_IDR 0 = X₀_IDR`,
  `Y_IDR' = -α_IDR * (Y_IDR - β_IDR * (G - h))`, `Y_IDR 0 = 0`;
* `IDR = (n * I_b + idr) * V_I`;
* at times with `ISR t > 0`, `HE t = (ISR t - IDR t) / ISR t` and `HE t = 1 - IDR t / ISR t`;
* `Φ_b = k₀₁ * C₁b / G_b`, `Φ_b_IDR = n * I_b / G_b`,
  `HE_b = 1 - (Φ_b_IDR * V_I) / (Φ_b * V_C)`, `Φ₁ = X₀ / ΔG`, `Φ₂ = β`,
  `Φ₁_IDR = X₀_IDR / ΔG` and `Φ₂_IDR = β_IDR`.

Source: G. Toffolo, M. Campioni, R. Basu, R. A. Rizza and C. Cobelli, "A minimal model of insulin
secretion and kinetics to assess hepatic insulin extraction", American Journal of
Physiology-Endocrinology and Metabolism 290(1) (2006), E169–E176, Methods, equations (1)–(17),
https://doi.org/10.1152/ajpendo.00473.2004. -/
def IsMinimalModel
    (k₀₁ k₂₁ k₁₂ m α β n m_IDR α_IDR β_IDR h X₀ X₀_IDR : ℝ)
    (C₁b V_C V_I I_b G_b ΔG : ℝ)
    (G U CP₁ CP₂ X Y I X_IDR Y_IDR isr idr ISR IDR HE : ℝ → ℝ)
    (Φ_b Φ_b_IDR HE_b Φ₁ Φ₂ Φ₁_IDR Φ₂_IDR : ℝ) : Prop :=
  (0 < k₀₁ ∧ 0 < k₂₁ ∧ 0 < k₁₂ ∧ 0 < m ∧ 0 < α ∧ 0 < β ∧ 0 < n ∧
    0 < m_IDR ∧ 0 < α_IDR ∧ 0 < β_IDR ∧
    0 < C₁b ∧ 0 < V_C ∧ 0 < V_I ∧ 0 < I_b ∧ 0 < G_b ∧ 0 < ΔG ∧ 0 ≤ X₀) ∧
  (∀ t : ℝ, 0 ≤ t → h ≤ G t) ∧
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
  Φ₁ = X₀ / ΔG ∧ Φ₂ = β ∧ Φ₁_IDR = X₀_IDR / ΔG ∧ Φ₂_IDR = β_IDR

end Domains.Biology.Physiology.InsulinSecretionHepaticExtraction
