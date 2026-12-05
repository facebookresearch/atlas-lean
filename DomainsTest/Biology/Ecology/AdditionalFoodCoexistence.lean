/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.AdditionalFoodCoexistence

/-! Tests for coexistence in the additional-food predator–pest model. With `γ = 3`, `β = 1`,
`δ = 3/4`, `α = ξ = 1`, `δ̂ = 1/4`, the coexistence equilibrium is `(2, 4/3)`, the threshold is
`10/3`, and the equilibrium is locally exponentially stable although `γ` exceeds the classical
bound `1 + α ξ = 2`. With `ξ = 0` the hypotheses `δ̂ > 0` and a positive equilibrium can hold
while `δ̂ = δ`, so `δ > δ̂` needs `ξ > 0`. Some parameters have a positive equilibrium with
`δ̂ < 0`. -/

@[expose] public section

namespace DomainsTest.Biology.Ecology.AdditionalFoodCoexistence

open Domains.Biology.Ecology.AdditionalFoodPredatorPest
open Domains.Biology.Ecology.AdditionalFoodCoexistence
open MathlibExt.Analysis.ODE

/-- The parameters `γ = 3`, `β = 1`, `δ = 3/4`, `α = 1` and `ξ = 1`. -/
noncomputable def ex : Params :=
  ⟨3, 1, 3 / 4, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem ex_effectiveDeath : effectiveDeath ex = 1 / 4 := by
  norm_num [effectiveDeath, ex]

private theorem ex_field : ex.field (2, 4 / 3) = 0 := by
  norm_num [Params.field, ex]

-- `(2, 4/3)` is the only positive equilibrium.
example : coexistencePest ex = 2 ∧ coexistencePredator ex = 4 / 3 := by
  have h := positiveEquilibrium.2.2 (by rw [ex_effectiveDeath]; norm_num) 2 (4 / 3) (by norm_num)
    (by norm_num) ex_field
  exact ⟨h.1.symm, h.2.symm⟩

-- The threshold is `10/3`, so `γ = 3` satisfies it but not the classical bound `γ < 1 + α ξ = 2`.
example : ex.γ < (1 + ex.α * ex.ξ) * (ex.β + effectiveDeath ex) / (ex.β - effectiveDeath ex) ∧
    ¬ ex.γ < 1 + ex.α * ex.ξ := by
  rw [ex_effectiveDeath]
  norm_num [ex]

-- So `(2, 4/3)` is locally exponentially stable and Lyapunov stable.
example : IsLocallyExponentiallyStable ex.field (2, 4 / 3) ∧
    IsLyapunovStable ex.field (2, 4 / 3) := by
  have h := (coexistence_isLocallyExponentiallyStable (p := ex)
    (by rw [ex_effectiveDeath]; norm_num) (by norm_num) (by norm_num) ex_field).2
    (by rw [ex_effectiveDeath]; norm_num [ex])
  exact ⟨h.2.1, h.2.2⟩

/-- The parameters `γ = 3`, `β = 1`, `δ = 1/2`, `α = 1` and `ξ = 0`, without additional food. -/
noncomputable def noFood : Params :=
  ⟨3, 1, 1 / 2, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, le_rfl⟩

-- Here `δ̂ = δ = 1/2 > 0` and `(1, 4/3)` is a positive equilibrium, yet `δ > δ̂` fails.
example : 0 < effectiveDeath noFood ∧ noFood.field (1, 4 / 3) = 0 ∧
    ¬ effectiveDeath noFood < noFood.δ := by
  norm_num [effectiveDeath, Params.field, noFood]

-- A positive equilibrium with `δ̂ < 0`.
example : ∃ p : Params, (∃ x y : ℝ, 0 < x ∧ 0 < y ∧ p.field (x, y) = 0) ∧
    effectiveDeath p < 0 := by
  let p : Params :=
    ⟨10, 1 / 2, 1, 1 / 10, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨h1, h2⟩ := coexistence_forces.2 p rfl rfl rfl rfl rfl
  exact ⟨p, ⟨6, 16 / 5, by norm_num, by norm_num, h1⟩, by rw [h2]; norm_num⟩

end DomainsTest.Biology.Ecology.AdditionalFoodCoexistence
