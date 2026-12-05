/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.AdditionalFoodPredatorPest
import Mathlib.Tactic.NormNum

/-!
# Tests for the additional-food predator–pest model

* With `γ = 1`, `β = 2`, `δ = 1`, `α = 0` and `ξ = 1`, the three hypotheses of
  `blowUp_of_abundant_food` hold (`β - δ α = 2`, `δ / (β - δ α) = 1/2 < ξ` and `β > δ`), and the
  predator's per-capita growth rate is at least `min (β ξ / (1 + α ξ) - δ, β - δ) = 1`.
* With `γ = 10`, `β = 1/2`, `δ = 1`, `α = 1/10` and `ξ = 10` (the example of the page),
  `β - δ α = 2/5 > 0` and `ξ > δ / (β - δ α) = 5/2`, but `β < δ`; the point `(6, 16/5)` is a zero
  of the field, and the constant solution there has positive densities while its predator density
  stays bounded, so the hypothesis `β > δ` cannot be dropped.
-/

namespace DomainsTest.Biology.Ecology.AdditionalFoodPredatorPest

open Filter Topology
open Domains.Biology.Ecology.AdditionalFoodPredatorPest

/-! ### Abundant high-quality additional food -/

-- `γ = 1`, `β = 2`, `δ = 1`, `α = 0` and `ξ = 1`.
private def p₁ : Params where
  γ := 1
  β := 2
  δ := 1
  α := 0
  ξ := 1
  γ_pos := one_pos
  β_pos := two_pos
  δ_pos := one_pos
  α_nonneg := le_rfl
  ξ_nonneg := zero_le_one

example : min (p₁.β * p₁.ξ / (1 + p₁.α * p₁.ξ) - p₁.δ) (p₁.β - p₁.δ) = 1 := by
  norm_num [p₁]

example (z : ℝ → ℝ × ℝ) (hz : p₁.IsSolution z) (h₁ : 0 < (z 0).1) (h₂ : 0 < (z 0).2) :
    (∀ t, 0 ≤ t → 0 < (z t).1) ∧ Tendsto (fun t => (z t).1) atTop (𝓝 0) ∧
      Tendsto (fun t => (z t).2) atTop atTop :=
  p₁.blowUp_of_abundant_food (by norm_num [p₁]) (by norm_num [p₁]) (by norm_num [p₁]) z hz h₁ h₂

-- The predator density grows at least like `y(0) e^t`.
example (z : ℝ → ℝ × ℝ) (hz : p₁.IsSolution z) (h₁ : 0 < (z 0).1) (h₂ : 0 < (z 0).2) {t : ℝ}
    (ht : 0 ≤ t) : (z 0).2 * Real.exp t ≤ (z t).2 := by
  have h := hz.exp_mul_le_snd h₁ h₂ ht
  have hη : min (p₁.β * p₁.ξ / (1 + p₁.α * p₁.ξ) - p₁.δ) (p₁.β - p₁.δ) = 1 := by
    norm_num [p₁]
  rwa [hη, one_mul] at h

/-! ### The hypothesis `β > δ` cannot be dropped -/

-- `γ = 10`, `β = 1/2`, `δ = 1`, `α = 1/10` and `ξ = 10`.
private noncomputable def p₂ : Params where
  γ := 10
  β := 1 / 2
  δ := 1
  α := 1 / 10
  ξ := 10
  γ_pos := by norm_num
  β_pos := by norm_num
  δ_pos := one_pos
  α_nonneg := by norm_num
  ξ_nonneg := by norm_num

example : 0 < p₂.β - p₂.δ * p₂.α ∧ p₂.δ / (p₂.β - p₂.δ * p₂.α) < p₂.ξ ∧ ¬ p₂.δ < p₂.β := by
  norm_num [p₂]

private theorem field_p₂ : p₂.field (6, 16 / 5) = (0, 0) := by
  norm_num [Params.field, p₂]

-- The constant solution at `(6, 16/5)`.
private theorem isSolution_p₂ : p₂.IsSolution fun _ => ((6 : ℝ), (16 / 5 : ℝ)) := fun t _ => by
  rw [field_p₂]
  exact hasDerivAt_const t _

-- Its predator density does not tend to infinity.
example : ¬ Tendsto (fun t => ((fun _ : ℝ => ((6 : ℝ), (16 / 5 : ℝ))) t).2) atTop atTop := by
  intro h
  obtain ⟨t, ht⟩ := (h.eventually (eventually_gt_atTop (4 : ℝ))).exists
  norm_num at ht

end DomainsTest.Biology.Ecology.AdditionalFoodPredatorPest
