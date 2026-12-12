/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.CaputoFabrizioSIS
import Mathlib.Tactic.NormNum

/-!
# Tests for the mixed-order Caputo–Fabrizio SIS equilibria

Concrete checks for the endemic and disease-free equilibria at `α = 1/2`,
`M = 1`, `β = 2`, `γ = 1` and conserved level `P = 15/4`.
-/

namespace DomainsTest.Biology.Epidemiology.CaputoFabrizioSIS

open Domains.Biology.Epidemiology.CaputoFabrizioSIS

example : equilibriumDenominator (1 / 2) 1 2 1 = 3 / 2 := by
  norm_num [equilibriumDenominator]

example : endemicSusceptible (1 / 2) 1 2 1 (15 / 4) = 5 / 2 := by
  norm_num [endemicSusceptible, equilibriumDenominator]

example : endemicInfected (1 / 2) 1 2 1 (15 / 4) = 5 / 2 := by
  norm_num [endemicInfected, equilibriumDenominator]

/-- The concrete endemic state is positive, conserved, and stationary. -/
example :
    0 < endemicSusceptible (1 / 2) 1 2 1 (15 / 4) ∧
      0 < endemicInfected (1 / 2) 1 2 1 (15 / 4) ∧
      conservedQuantity (1 / 2) 1 2 1
          (endemicSusceptible (1 / 2) 1 2 1 (15 / 4))
          (endemicInfected (1 / 2) 1 2 1 (15 / 4)) = 15 / 4 ∧
      infectedField 2 1
          (endemicSusceptible (1 / 2) 1 2 1 (15 / 4))
          (endemicInfected (1 / 2) 1 2 1 (15 / 4)) = 0 :=
  endemic_equilibrium (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- The corresponding disease-free state is `(15/4, 0)`. -/
example : conservedQuantity (1 / 2) 1 2 1 (15 / 4) 0 = 15 / 4 ∧
    infectedField 2 1 (15 / 4) 0 = 0 := by
  simpa using (diseaseFree_equilibrium (α := (1 / 2 : ℝ)) (M := 1) (β := 2) (γ := 1)
    (P := 15 / 4) one_ne_zero)

/-- Below threshold, the endemic formula is negative and hence not a nonnegative equilibrium. -/
example : endemicInfected (1 / 2) 1 1 2 3 < 0 := by
  norm_num [endemicInfected, equilibriumDenominator]

end DomainsTest.Biology.Epidemiology.CaputoFabrizioSIS
