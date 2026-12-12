/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.OptimalDietChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the zero-one rule of optimal diet choice

Two prey types with search time `τs = 1`, encounter probability `p₂ = 1/2` of prey `2`, energies
`e₁ = 2`, `e₂ = 1` and handling times `h₁ = 1`, `h₂ = 2`, so profitabilities `2` and `1/2`, and the
critical encounter probability `p₁* = e₂ τs / (e₁ h₂ - e₂ h₁) = 1/3`:

* `p₁ = 1/4 < p₁*`: `p₁ e₁ / (τs + p₁ h₁) = 2/5 < 1/2`, so prey `2` is taken; `(1, 1)` is the only
  optimal diet and the only Nash equilibrium, with `R(1, 1) = 4/9 > R(1, 0) = 2/5`;
* `p₁ = 1/2 > p₁*`, with `p₁ + p₂ = 1`: `p₁ e₁ / (τs + p₁ h₁) = 2/3 > 1/2`, so prey `2` is
  rejected; `(1, 0)` is the only optimal diet and Nash equilibrium;
* `p₁ = 1/3 = p₁*`: `p₁ e₁ / (τs + p₁ h₁) = 1/2`, and every `(1, q₂)` is optimal and a Nash
  equilibrium, for example `(1, 1/2)`;
* without prey `2`, `p₂ = 0`, the rate does not depend on `q₂`, so `(1, 1/2)` is optimal although
  `p₁ = 1/4 < 1/3`: the zero-one rule needs `p₂ > 0`;
* the functional response to prey `1` with `N = 2`, `τs = 1/2`, density `x = 1` of prey `1` and no
  prey `2` is the Holling type II value `x / (1 + x h₁) = 1/2`;
* in the prey recognition game with the parameters of Figure 7(a) of the source and `τr = 1/10`,
  attacking at once has rate `3/5` and always recognizing has rate `5/8`.
-/

namespace DomainsTest.Biology.Ecology.OptimalDietChoice

open Set
open Domains.Biology.Ecology.OptimalDietChoice
open Domains.Biology.Ecology.OptimalDietChoice.DietChoiceParams

-- The diet parameters with encounter probability `p₁` of prey `1`.
private noncomputable def diet (p₁ : ℝ) : DietChoiceParams where
  τs := 1
  p₁ := p₁
  p₂ := 1 / 2
  e₁ := 2
  e₂ := 1
  h₁ := 1
  h₂ := 2

/-- The critical encounter probability is `1/3`. -/
example (p₁ : ℝ) : (diet p₁).criticalEncounterProb = 1 / 3 := by
  norm_num [criticalEncounterProb, diet]

/-- Below the threshold, `p₁ = 1/4`: the rates of the two candidate diets. -/
example : (diet (1 / 4)).energyIntakeRate 1 1 = 4 / 9 ∧
    (diet (1 / 4)).energyIntakeRate 1 0 = 2 / 5 := by
  norm_num [energyIntakeRate, diet]

/-- Below the threshold, `p₁ = 1/4`: `(1, 1)` is the only Nash equilibrium. -/
example (σ : Fin 2 → Icc (0 : ℝ) 1) :
    (diet (1 / 4)).dietChoiceGame.IsNash σ ↔ (σ 0 : ℝ) = 1 ∧ (σ 1 : ℝ) = 1 :=
  (dietChoiceGame_isNash_iff (diet (1 / 4)) (by norm_num [diet]) (by norm_num [diet])
    (by norm_num [diet]) (by norm_num [diet]) (by norm_num [diet]) (by norm_num [diet])
    (by norm_num [diet]) (by norm_num [diet]) σ).2.1 (by norm_num [criticalEncounterProb, diet])

/-- Above the threshold, `p₁ = 1/2` with `p₁ + p₂ = 1`: `(1, 0)` is the only optimal diet. -/
example (q₁ q₂ : ℝ) : (diet (1 / 2)).IsOptimalDiet q₁ q₂ ↔ q₁ = 1 ∧ q₂ = 0 :=
  (isOptimalDiet_zero_one (diet (1 / 2)) (by norm_num [diet]) (by norm_num [diet])
    (by norm_num [diet]) (by norm_num [diet]) (by norm_num [diet]) (by norm_num [diet])
    (by norm_num [diet]) (by norm_num [diet])).2.2.1 (by norm_num [diet]) q₁ q₂

/-- At the threshold, `p₁ = 1/3`: `(1, 1/2)` is an optimal diet, and the Nash equilibria are the
profiles with `σ 0 = 1`. -/
example : (diet (1 / 3)).IsOptimalDiet 1 (1 / 2) ∧ ∀ σ : Fin 2 → Icc (0 : ℝ) 1,
    ((diet (1 / 3)).dietChoiceGame.IsNash σ ↔ (σ 0 : ℝ) = 1) := by
  have hzo := isOptimalDiet_zero_one (diet (1 / 3)) (by norm_num [diet]) (by norm_num [diet])
    (by norm_num [diet]) (by norm_num [diet]) (by norm_num [diet]) (by norm_num [diet])
    (by norm_num [diet]) (by norm_num [diet])
  refine ⟨(hzo.2.2.2 (by norm_num [diet]) 1 (1 / 2)).2 ⟨rfl, by norm_num, by norm_num⟩,
    fun σ => (dietChoiceGame_isNash_iff (diet (1 / 3)) (by norm_num [diet]) (by norm_num [diet])
      (by norm_num [diet]) (by norm_num [diet]) (by norm_num [diet]) (by norm_num [diet])
      (by norm_num [diet]) (by norm_num [diet]) σ).2.2.2 ?_⟩
  norm_num [criticalEncounterProb, diet]

/-- Without prey `2`, `p₂ = 0`, the rate does not depend on `q₂`: `(1, 1/2)` is optimal although
`p₁ = 1/4` is below `1/3`. -/
example : ({ diet (1 / 4) with p₂ := 0 } : DietChoiceParams).IsOptimalDiet 1 (1 / 2) := by
  refine ⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, by norm_num⟩, fun r₁ hr₁ r₂ _ => ?_⟩
  norm_num [energyIntakeRate, diet]
  rw [div_le_div_iff₀ (by nlinarith [hr₁.1]) (by norm_num)]
  nlinarith [hr₁.1, hr₁.2]

/-- The Holling type II reduction: with `N = 2`, `τs = 1/2`, `p₁ = 1/2` (density `x = 1`), no
prey `2` and `h₁ = 1`, the functional response to prey `1` at `q₁ = 1` is `1 / (1 + 1) = 1/2`. -/
example : ({ diet (1 / 2) with τs := 1 / 2, p₂ := 0 } : DietChoiceParams).dietFunctionalResponse
    1 0 0 = 1 / 2 := by
  have h := (dietFunctionalResponse_eq_density
    ({ diet (1 / 2) with τs := 1 / 2, p₂ := 0 } : DietChoiceParams) (N := 2) (x := 1) (y := 0)
    (by norm_num) (by norm_num) (by norm_num [diet]) (by norm_num) 1 0).2.2 rfl
  rw [h]
  norm_num [diet]

/-- The prey recognition game with the parameters of Figure 7(a) and `τr = 1/10`: attacking every
encountered prey at once has rate `3/5`, always recognizing and attacking only prey `1` has rate
`5/8`. -/
example : ({ τs := 1, p₁ := 1 / 2, p₂ := 1 / 2, e₁ := 2, e₂ := 1, h₁ := 1, h₂ := 2, τr := 1 / 10 } :
      PreyRecognitionParams).recognitionIntakeRate 1 1 = 3 / 5 ∧
    ({ τs := 1, p₁ := 1 / 2, p₂ := 1 / 2, e₁ := 2, e₂ := 1, h₁ := 1, h₂ := 2, τr := 1 / 10 } :
      PreyRecognitionParams).recognitionIntakeRate 0 0 = 5 / 8 := by
  norm_num [PreyRecognitionParams.recognitionIntakeRate]

end DomainsTest.Biology.Ecology.OptimalDietChoice
