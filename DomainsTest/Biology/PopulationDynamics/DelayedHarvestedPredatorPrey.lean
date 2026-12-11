/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.DelayedHarvestedPredatorPrey
import Mathlib.Tactic.NormNum

open DelayedHarvestedPredatorPrey Complex

-- Positive harvests, an exact positive equilibrium and strict zero-delay stability.
example : field 6 3 2 2 1 1 1 1 1 1 = 0 := by norm_num [field, Prod.ext_iff]

example : ∀ z : ℂ, (coefficients 6 3 2 2 1 1 1).characteristic 0 z = 0 → z.re < 0 := by
  apply (zeroDelay_stability_iff ..).mpr
  norm_num [coefficients]

-- The frequency polynomial is u² - 15u + 16; the two roots are distinct and positive.
example : ∀ ω > (0 : ℝ), ∀ τ ≥ (0 : ℝ),
    let q := coefficients 6 3 2 2 1 1 1
    (q.characteristic τ (ω * I) = 0 ∧ q.characteristic τ (-(ω * I)) = 0) ↔
      (ω ^ 2 = (15 - √161) / 2 ∨ ω ^ 2 = (15 + √161) / 2) ∧
        ∃ n : ℕ, τ = (q.phase ω + n * (2 * Real.pi)) / ω := by
  have h := criticalDelays 6 3 2 2 1 1 1 1 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [field, Prod.ext_iff])
    (by norm_num [coefficients]) (by norm_num [coefficients])
  convert h.2.2 using 1 <;> norm_num [coefficients]
