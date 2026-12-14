/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.BloodOxygenContentLaw
import Mathlib.Tactic.NormNum

/-! # Tests for `blood_oxygen_content`

Positive nonzero physiological evaluation of `blood_oxygen_content` and a genuine negative
boundary test showing that injectivity in hemoglobin concentration fails when the positivity
hypothesis $0 < S$ on oxygen saturation is dropped ($S = 0 \in [0, 1]$).
-/

namespace WantedExt.Biology.BloodOxygenContentWanted.Test

open Set

/-- Positive nonzero test: at arterial physiology $K = 1.39$, $\mathrm{Hb} = 15$, $S = 1$,
$\alpha = 0.00314$, $P = 100$, the total blood oxygen content is $21.164 \ne 0$, and at
positive saturation equal oxygen contents force equal hemoglobin concentrations. -/
example :
    bloodOxygenContent 1.39 15 1 0.00314 100 = 21.164 ∧
    bloodOxygenContent 1.39 15 1 0.00314 100 ≠ 0 ∧
    (∀ h₁ h₂ : ℝ, 0 ≤ h₁ → 0 ≤ h₂ →
      bloodOxygenContent 1.39 h₁ 0.75 0.00314 40 =
        bloodOxygenContent 1.39 h₂ 0.75 0.00314 40 → h₁ = h₂) := by
  have h1 := blood_oxygen_content (K := 1.39) (Hb := 15) (S := 1) (α := 0.00314) (P := 100)
    (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num)
  have h2 := blood_oxygen_content (K := 1.39) (Hb := 12) (S := 0.75) (α := 0.00314) (P := 40)
    (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hval : bloodOxygenContent 1.39 15 1 0.00314 100 = 21.164 := by
    rw [h1.2.2.2.1]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num, h2.2.2.1 (by norm_num)⟩

/-- Negative boundary test: dropping only $0 < S$ by taking $S = 0 \in [0, 1]$ (with all other
hypotheses $K > 0$, $\alpha > 0$, $\mathrm{Hb} \ge 0$, $P \ge 0$ satisfied), distinct
hemoglobin concentrations $h_1 = 10$ and $h_2 = 15$ produce identical oxygen content $0.314$,
so injectivity in hemoglobin concentration genuinely fails. -/
example :
    ¬ (∀ h₁ h₂ : ℝ, 0 ≤ h₁ → 0 ≤ h₂ →
      bloodOxygenContent 1.39 h₁ 0 0.00314 100 =
        bloodOxygenContent 1.39 h₂ 0 0.00314 100 → h₁ = h₂) := by
  intro hinj
  have heq : (10 : ℝ) = 15 := hinj 10 15 (by norm_num) (by norm_num) (by
    simp only [bloodOxygenContent]
    norm_num)
  norm_num at heq

end WantedExt.Biology.BloodOxygenContentWanted.Test
