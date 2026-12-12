/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.AdditionalFoodPredatorPestCompetition
import Mathlib.Tactic.NormNum

/-!
# Tests for the additional-food predator–pest model with competition

With `α = 1/10`, `β = 2`, `δ = 1/5`, `ξ = 1` and `γ = 3`, the standing hypotheses hold and
`c₂* = 2160/1681`, `c₃* = 178/121`, `1 + α ξ = 11/10 < γ`:

* for `c = 7/5`, `c₂* < c < c₃*`, so the pest-free state is locally exponentially stable and
  there are exactly two interior equilibria;
* for `c = 2`, `c > c₃*`, so the roots of the cubic in `(0, γ)`, counted with multiplicity, number
  one or three.
-/

namespace DomainsTest.Biology.Ecology.AdditionalFoodPredatorPestCompetition

open Domains.Biology.Ecology.AdditionalFoodPredatorPestCompetition
open MathlibExt.Analysis.ODE (IsLocallyExponentiallyStable)

-- `α = 1/10`, `β = 2`, `δ = 1/5`, `ξ = 1`, `γ = 3` and competition coefficient `c`.
private noncomputable def params (c : ℝ) (hc : 0 < c) : Params where
  γ := 3
  β := 2
  δ := 1 / 5
  α := 1 / 10
  ξ := 1
  γ_pos := three_pos
  β_pos := two_pos
  δ_pos := by norm_num
  α_nonneg := by norm_num
  ξ_nonneg := zero_le_one
  c := c
  c_pos := hc

private theorem params_standing (c : ℝ) (hc : 0 < c) :
    (params c hc).α < 1 ∧ (params c hc).δ * (params c hc).α < (params c hc).β ∧
      (params c hc).δ / ((params c hc).β - (params c hc).δ * (params c hc).α) < (params c hc).ξ ∧
      (params c hc).ξ < 1 / (1 - (params c hc).α) := by
  norm_num [params]

example (c : ℝ) (hc : 0 < c) : (params c hc).c₂ = 2160 / 1681 := by
  norm_num [params, Params.c₂]

example (c : ℝ) (hc : 0 < c) : (params c hc).c₃ = 178 / 121 := by
  norm_num [params, Params.c₃]

-- `c = 7/5`: local exponential stability of the pest-free state and two interior equilibria.
example : IsLocallyExponentiallyStable (params (7 / 5) (by norm_num)).field
    (0, (params (7 / 5) (by norm_num)).pestFreeDensity) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := params_standing (7 / 5) (by norm_num)
  exact competition_thresholds.2.2.1 _ h₁ h₂ h₃ h₄ (by norm_num [params, Params.c₃])

example : {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧
    (params (7 / 5) (by norm_num)).field z = 0}.ncard = 2 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := params_standing (7 / 5) (by norm_num)
  exact competition_thresholds.2.2.2.1 _ h₁ h₂ h₃ h₄ (by norm_num [params])
    (by norm_num [params, Params.c₂]) (by norm_num [params, Params.c₃])

-- `c = 2`: one or three roots of the cubic in `(0, γ)`, counted with multiplicity.
example : ((params 2 two_pos).cubic.roots.filter
      (fun x => 0 < x ∧ x < (params 2 two_pos).γ)).card = 1 ∨
    ((params 2 two_pos).cubic.roots.filter
      (fun x => 0 < x ∧ x < (params 2 two_pos).γ)).card = 3 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := params_standing 2 two_pos
  exact competition_thresholds.2.1 _ h₁ h₂ h₃ h₄ (by norm_num [params, Params.c₃])

end DomainsTest.Biology.Ecology.AdditionalFoodPredatorPestCompetition
