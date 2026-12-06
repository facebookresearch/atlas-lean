/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.TwoPatchAdditionalFood
import Mathlib.Tactic.NormNum

/-!
# Tests for the two-patch additional-food model

* Without drift, with `k_p = k_c = 1`, `ε₁ = ε₂ = 2`, `δ₁ = δ₂ = 1`, `α = 0` and `ξ = 1`, the
  hypotheses of part 1 of `drift_prevents_blowUp` hold (`ξ_critical = 1/2 < 1`), so the predator
  density in the additional-food patch tends to infinity.
* With `ε₁ = 1`, `ξ = 1`, `α = 1`, `δ₁ = 1/4` and `q₁ = 1/2`, `ε₁ ξ / (1 + α ξ) = 1/2 < 3/4 =
  δ₁ + q₁`, so part 2 bounds the predator density `y₁` of every solution with
  `x₁(0), y₁(0) > 0`, whatever the densities in the crop field, and
  `drift_keeps_predators_positive_and_bounded` keeps both predator densities positive and
  bounded, although `max (1, ε₁ ξ / (1 + α ξ)) = 1 > δ₁ + q₁`, so the source's condition fails.
  For these food parameters, `(x + ξ) / (1 + x + α ξ) ≤ ξ / (1 + α ξ)` fails at `x = 1`.
-/

namespace DomainsTest.Biology.Ecology.TwoPatchAdditionalFood

open Filter Topology
open Domains.Biology.Ecology.TwoPatchAdditionalFood

/-! ### No drift: predator blow-up in the additional-food patch -/

private noncomputable def p₁ : Params where
  kp := 1
  kc := 1
  α := 0
  ξ := 1
  ε₁ := 2
  ε₂ := 2
  δ₁ := 1
  δ₂ := 1
  q₁ := 0
  q₂ := 0
  kp_pos := one_pos
  kc_pos := one_pos
  α_nonneg := le_rfl
  ξ_nonneg := zero_le_one
  ε₁_pos := two_pos
  ε₂_pos := two_pos
  δ₁_pos := one_pos
  δ₂_pos := one_pos
  q₁_nonneg := le_rfl
  q₂_nonneg := le_rfl

example : p₁.δ₁ / (p₁.ε₁ - p₁.α * p₁.δ₁) = 1 / 2 := by norm_num [p₁]

example (z : ℝ → Fin 4 → ℝ) (hz : p₁.IsSolution z) (h₀ : 0 < z 0 0) (h₁ : 0 < z 0 1) :
    Tendsto (fun t => z t 1) atTop atTop :=
  drift_prevents_blowUp.1 p₁ rfl (by norm_num [p₁]) (by norm_num [p₁]) (by norm_num [p₁]) z hz
    h₀ h₁

/-! ### Drift: bounded predators, beyond the source's condition -/

private noncomputable def p₂ : Params where
  kp := 1
  kc := 1
  α := 1
  ξ := 1
  ε₁ := 1
  ε₂ := 2
  δ₁ := 1 / 4
  δ₂ := 1
  q₁ := 1 / 2
  q₂ := 1 / 3
  kp_pos := one_pos
  kc_pos := one_pos
  α_nonneg := zero_le_one
  ξ_nonneg := zero_le_one
  ε₁_pos := one_pos
  ε₂_pos := two_pos
  δ₁_pos := by norm_num
  δ₂_pos := one_pos
  q₁_nonneg := by norm_num
  q₂_nonneg := by norm_num

example : p₂.ε₁ * p₂.ξ / (1 + p₂.α * p₂.ξ) < p₂.δ₁ + p₂.q₁ := by norm_num [p₂]

example : ¬ max 1 (p₂.ε₁ * p₂.ξ / (1 + p₂.α * p₂.ξ)) < p₂.δ₁ + p₂.q₁ := by norm_num [p₂]

example : ¬ ((1 : ℝ) + p₂.ξ) / (1 + 1 + p₂.α * p₂.ξ) ≤ p₂.ξ / (1 + p₂.α * p₂.ξ) := by
  norm_num [p₂]

example (z : ℝ → Fin 4 → ℝ) (hz : p₂.IsSolution z) (h₀ : 0 < z 0 0) (h₁ : 0 < z 0 1) :
    ∃ M : ℝ, ∀ t, 0 ≤ t → |z t 1| ≤ M :=
  drift_prevents_blowUp.2 p₂ (by norm_num [p₂]) z hz h₀ h₁

example (z : ℝ → Fin 4 → ℝ) (hz : p₂.IsSolution z) (h0 : ∀ i, 0 < z 0 i) :
    ∃ M : ℝ, ∀ t, 0 ≤ t → 0 < z t 1 ∧ z t 1 ≤ M ∧ 0 < z t 3 ∧ z t 3 ≤ M :=
  drift_keeps_predators_positive_and_bounded p₂ (by norm_num [p₂]) z hz h0

end DomainsTest.Biology.Ecology.TwoPatchAdditionalFood
