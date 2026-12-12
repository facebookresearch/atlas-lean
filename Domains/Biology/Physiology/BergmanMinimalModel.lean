/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Bergman minimal model of glucose disappearance

The Bergman minimal model `WantedExt.Biology.BergmanMinimalModelWanted.bergmanMinimalModel` of
glucose disappearance after an intravenous bolus: its solution predicate together with the
glucose-effectiveness and insulin-sensitivity indices, recorded in the structure `MinimalModel`.
The declarations keep the full names under which they were stated with the wanted definition, so
their pages stay linked.
-/

@[expose] public section

namespace WantedExt.Biology.BergmanMinimalModelWanted

/-- A model record consists of a predicate on pairs of real functions `G, X` and two
positive indices. The predicate holds exactly when `G(0) = G₀`, `X(0) = 0`, and for
every `t ≥ 0`, `G′(t) = −(p₁ + X(t))G(t) + p₁G_b` and
`X′(t) = −p₂X(t) + p₃(I(t) − I_b)`, with derivatives taken within `[0, ∞)`.
The indices are glucose effectiveness `S_G = p₁` and insulin sensitivity
`S_I = p₃ / p₂`. -/
structure MinimalModel (G_b I_b G_0 p₁ p₂ p₃ : ℝ) (I : ℝ → ℝ) where
  /-- The relation specifying admissible glucose and remote insulin-action trajectories. -/
  isSolution : (ℝ → ℝ) → (ℝ → ℝ) → Prop
  /-- The complete initial-value problem on nonnegative time. -/
  solution_iff : ∀ G X : ℝ → ℝ, isSolution G X ↔
    G 0 = G_0 ∧ X 0 = 0 ∧
      ∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt G (-(p₁ + X t) * G t + p₁ * G_b) (Set.Ici 0) t ∧
        HasDerivWithinAt X (-p₂ * X t + p₃ * (I t - I_b)) (Set.Ici 0) t
  /-- Fractional insulin-independent glucose uptake rate, `S_G`. -/
  glucoseEffectiveness : ℝ
  glucoseEffectiveness_eq : glucoseEffectiveness = p₁
  glucoseEffectiveness_pos : 0 < glucoseEffectiveness
  /-- Insulin sensitivity index, `S_I`. -/
  insulinSensitivity : ℝ
  insulinSensitivity_eq : insulinSensitivity = p₃ / p₂
  insulinSensitivity_pos : 0 < insulinSensitivity

/-- **Bergman minimal model of glucose disappearance (Model VI).** For basal glucose
`G_b > 0`, basal insulin `I_b ≥ 0`, initial post-bolus glucose `G_0 > 0`, positive
rates `p₁, p₂, p₃`, and a measured insulin profile continuous on `[0, ∞)`, specify
exactly the trajectories satisfying
`G' = -(p₁ + X)G + p₁ G_b`, `G(0) = G_0`,
`X' = -p₂ X + p₃ (I - I_b)`, and `X(0) = 0`.
The indices are glucose effectiveness `S_G = p₁ > 0` and insulin
sensitivity `S_I = p₃ / p₂ > 0`. Derivatives are taken within `[0, ∞)`, so the
condition at zero is a right derivative.

Sources: R. N. Bergman, Y. Z. Ider, C. R. Bowden and C. Cobelli,
"Quantitative estimation of insulin sensitivity", American Journal of
Physiology-Endocrinology and Metabolism 236(6) (1979), E667–E677, Model VI,
https://doi.org/10.1152/ajpendo.1979.236.6.E667;
R. N. Bergman, L. S. Phillips and C. Cobelli,
"Physiologic evaluation of factors controlling glucose tolerance in man:
measurement of insulin sensitivity and beta-cell glucose sensitivity from the
response to intravenous glucose", Journal of Clinical Investigation 68(6)
(1981), 1456–1467, https://doi.org/10.1172/JCI110398. -/
@[nolint unusedArguments]
noncomputable def bergmanMinimalModel (G_b I_b G_0 p₁ p₂ p₃ : ℝ) (I : ℝ → ℝ)
    (hG_b : 0 < G_b) (hI_b : 0 ≤ I_b) (hG_0 : 0 < G_0)
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃)
    (hI : ContinuousOn I (Set.Ici 0)) : MinimalModel G_b I_b G_0 p₁ p₂ p₃ I where
  isSolution G X := G 0 = G_0 ∧ X 0 = 0 ∧
    ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt G (-(p₁ + X t) * G t + p₁ * G_b) (Set.Ici 0) t ∧
      HasDerivWithinAt X (-p₂ * X t + p₃ * (I t - I_b)) (Set.Ici 0) t
  solution_iff _ _ := Iff.rfl
  glucoseEffectiveness := p₁
  glucoseEffectiveness_eq := rfl
  glucoseEffectiveness_pos := hp₁
  insulinSensitivity := p₃ / p₂
  insulinSensitivity_eq := rfl
  insulinSensitivity_pos := div_pos hp₃ hp₂

end WantedExt.Biology.BergmanMinimalModelWanted
