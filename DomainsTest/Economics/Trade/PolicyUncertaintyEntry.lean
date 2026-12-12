/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Trade.PolicyUncertaintyEntry

/-! # Checks for the Handley–Limão model of export entry under trade policy uncertainty -/

namespace DomainsTest.Economics.Trade.PolicyUncertaintyEntry

open Domains.Economics.PolicyUncertaintyEntry

-- From the intermediate state the policy moves to the high state with probability `γ λ₂`.
example (M : Model) : M.transition 1 2 = M.γ * M.lam₂ := by
  simp [Model.transition]

-- Each row of the transition matrix sums to `1`.
example (M : Model) (m : Fin 3) : ∑ m', M.transition m m' = 1 := by
  fin_cases m <;> simp [Model.transition, Fin.sum_univ_three]
  ring

-- Without policy uncertainty (`γ = 0`) the uncertainty factor is `1`.
example (M : Model) (ω : ℝ) : M.uncertaintyFactor ω 0 = 1 := by
  simp [Model.uncertaintyFactor, Model.spell]

end DomainsTest.Economics.Trade.PolicyUncertaintyEntry
