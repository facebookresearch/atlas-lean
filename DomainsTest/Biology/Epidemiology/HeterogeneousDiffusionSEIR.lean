/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.HeterogeneousDiffusionSEIR
import Mathlib.Tactic.Ring

open Domains.Biology.Epidemiology.HeterogeneousDiffusionSEIR

-- All transfers between compartments cancel in the total population equation.
example {d : ℕ} (r : Rates) (β : Reactions d) (q : TimePoint d) (u : Compartment → ℝ) :
    (∑ c, reaction r β q u c) = 0 := by
  norm_num [Fin.sum_univ_succ, reaction]
  ring

-- The linearized transfers also sum to zero, so their transpose annihilates constants.
example {d : ℕ} (r : Rates) (β : Reactions d) (bi' be' : TimePoint d → ℝ → ℝ)
    (q : TimePoint d) (u w : Compartment → ℝ) :
    (∑ c, reactionLinearized r β bi' be' q u w c) = 0 := by
  norm_num [Fin.sum_univ_succ, reactionLinearized]
  ring

-- Changing the state density does not change a mobility coefficient.
example {d : ℕ} (κ : Mobility d) (c : Compartment) (q : TimePoint d) (n₁ n₂ : ℝ) :
    constantInDensity κ c q n₁ = constantInDensity κ c q n₂ := rfl
