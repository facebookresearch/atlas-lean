/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.SterileInsectRemating

/-!
# Tests for the sterile insect release model with re-mating

Witnesses for the declarations of `Domains.Biology.Ecology.SterileInsectRemating` with the
parameters `K = νA = μA = μM = μF = μ_{F,WW} = μ_{F,WS} = μ_{F,SW} = μS = γ = 1`, `r = 1 / 2`,
`b_W = 8`, `b_WW = b_WS = b_SW = 4` and no re-mating (`δ = δS = 0`):

* `ℛ(0) = 𝒩(0) = 2`, so that the wild population persists (`ℛ > 1`), and `ε_max = 1 / ℛ(0) = 1 / 2`;
* the pest-free state is an equilibrium of the release model for every `ε` and `Λ`;
* the wild positive equilibrium is an equilibrium of the wild model (`wildField_wildEquilibrium`);
* for `ε = 5 / 8 > ε_max = 1 / 2` and `Λ = 1 / 3` the state `(1/3, 1/6, 1/8, 1/24, 0, 0, 0)` is a
  positive equilibrium of the release model.
-/

open Domains.Biology.Ecology.SterileInsectRemating

namespace DomainsTest.Biology.Ecology.SterileInsectRemating

/-- The parameters of the tests. -/
noncomputable def params : Params where
  K := 1
  νA := 1
  μA := 1
  r := 1 / 2
  μM := 1
  μF := 1
  μFWW := 1
  μFWS := 1
  μFSW := 1
  bW := 8
  bWW := 4
  bWS := 4
  bSW := 4
  μS := 1
  γ := 1
  δ := 0
  δS := 0
  K_pos := one_pos
  νA_pos := one_pos
  μA_pos := one_pos
  r_pos := by norm_num
  r_lt_one := by norm_num
  μM_pos := one_pos
  μF_pos := one_pos
  μFWW_pos := one_pos
  μFWS_pos := one_pos
  μFSW_pos := one_pos
  bW_pos := by norm_num
  bWW_pos := by norm_num
  bWS_pos := by norm_num
  bSW_pos := by norm_num
  μS_pos := one_pos
  γ_pos := one_pos
  δ_nonneg := le_rfl
  δ_le_δS := le_rfl

/-- The basic offspring number is `ℛ(0) = 𝒩(0) = 2`. -/
example : params.singleMatedOffspring = 2 ∧ params.basicOffspring = 2 := by
  have h1 : params.singleMatedOffspring = 2 := by
    simp [Params.singleMatedOffspring, params]
    norm_num
  refine ⟨h1, ?_⟩
  rw [Params.basicOffspring_eq, h1]
  simp [params]

/-- Without re-mating the ceiling is `ε_max = 1 / ℛ(0) = 1 / 2`. -/
example : params.epsMax = 1 / 2 := by
  have h := params.epsMax_of_no_remating rfl rfl
  have hR : params.basicOffspring = 2 := by
    rw [Params.basicOffspring_eq]
    simp [Params.singleMatedOffspring, params]
    norm_num
  rw [h, hR]

/-- The pest-free state is an equilibrium of the release model. -/
example (ε Λ : ℝ) : params.releaseField ε Λ 0 = 0 := by
  ext i
  fin_cases i <;> simp [Params.releaseField]

/-- The wild positive equilibrium. -/
example : params.wildField params.wildEquilibrium = 0 := params.wildField_wildEquilibrium

/-- Above the ceiling there is a positive equilibrium: `ε = 5 / 8 > 1 / 2 = ε_max`, `Λ = 1 / 3`. -/
example : (![1 / 3, 1 / 6, 1 / 8, 1 / 24, 0, 0, 0] : Fin 7 → ℝ) ∈
    params.positiveEquilibria (5 / 8) (1 / 3) := by
  refine ⟨⟨fun i => ?_, ?_⟩, ?_, ?_⟩
  · fin_cases i <;> norm_num
  · simp [params]
    norm_num
  · simp
  · ext i
    fin_cases i <;> simp [Params.releaseField, Params.sterileStrength, params] <;> norm_num

end DomainsTest.Biology.Ecology.SterileInsectRemating
