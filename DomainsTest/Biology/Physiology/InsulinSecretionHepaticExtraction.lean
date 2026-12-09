/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.InsulinSecretionHepaticExtraction

/-!
# Tests for the minimal models of insulin secretion and hepatic insulin extraction

* With every positive parameter `1`, `h = 1`, glucose constantly at the threshold, no exogenous
  insulin and empty initial pools, the basal steady state (all deviations zero,
  `ISR = IDR = 1`, `HE = 0`) satisfies the model, with `Φ_b = Φ_b_IDR = 1`, `HE_b = 0`,
  `Φ₁ = Φ₁_IDR = 0` and `Φ₂ = Φ₂_IDR = 1`.
* Glucose below the threshold at time `0` violates the model.
-/

namespace Domains.Biology.Physiology.InsulinSecretionHepaticExtraction

/-- The basal steady state satisfies the model. -/
example : IsMinimalModel 1 1 1 1 1 1 1 1 1 1 1 0 0 1 1 1 1 1 1
    (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 1) (fun _ => 1) (fun _ => 0) 1 1 0 0 1 0 1 := by
  unfold IsMinimalModel
  norm_num [hasDerivWithinAt_const]

/-- Glucose below the threshold violates the model. -/
example (k₀₁ k₂₁ k₁₂ m α β n m_IDR α_IDR β_IDR X₀ X₀_IDR : ℝ) (C₁b V_C V_I I_b G_b ΔG : ℝ)
    (U CP₁ CP₂ X Y I X_IDR Y_IDR isr idr ISR IDR HE : ℝ → ℝ)
    (Φ_b Φ_b_IDR HE_b Φ₁ Φ₂ Φ₁_IDR Φ₂_IDR : ℝ) :
    ¬ IsMinimalModel k₀₁ k₂₁ k₁₂ m α β n m_IDR α_IDR β_IDR 1 X₀ X₀_IDR C₁b V_C V_I I_b G_b ΔG
      (fun _ => 0) U CP₁ CP₂ X Y I X_IDR Y_IDR isr idr ISR IDR HE
      Φ_b Φ_b_IDR HE_b Φ₁ Φ₂ Φ₁_IDR Φ₂_IDR := by
  intro hM
  have h0 := hM.2.1 0 le_rfl
  norm_num at h0

end Domains.Biology.Physiology.InsulinSecretionHepaticExtraction
