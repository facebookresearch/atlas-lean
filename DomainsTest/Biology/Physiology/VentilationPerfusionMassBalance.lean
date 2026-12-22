/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.VentilationPerfusionMassBalance
import Mathlib.Tactic.NormNum

/-!
# Tests of the ventilation-perfusion mass-balance equation

The example uses fixed real inputs to test the algebraic ratio when both balances are
assumed. It is not a unit-calibrated physiological example: `bloodOxygenContent` gives
content per dL, whereas the conventional factor `863` applies to content per mL.
-/

namespace DomainsTest.Biology.Physiology.VentilationPerfusionMassBalance

open WantedExt.Biology.BloodOxygenContentWanted
open WantedExt.Biology.VentilationPerfusionMassBalanceWanted

example (VA Q VO2 : ℝ) (hVA : 0 < VA) (hQ : 0 < Q)
    (hgas : VA * (150 - 100) = 863 * VO2)
    (hblood : VO2 = Q * (bloodOxygenContent 1.39 15 1 0.00314 100 - 15)) :
    VA / Q = 863 * (bloodOxygenContent 1.39 15 1 0.00314 100 - 15) / (150 - 100) :=
  (ventilation_perfusion_mass_balance hVA hQ (by norm_num) ⟨by norm_num, by norm_num⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ rfl
    (by norm_num [bloodOxygenContent]) (by norm_num) hgas hblood).2

#print axioms ventilation_perfusion_mass_balance

end DomainsTest.Biology.Physiology.VentilationPerfusionMassBalance
