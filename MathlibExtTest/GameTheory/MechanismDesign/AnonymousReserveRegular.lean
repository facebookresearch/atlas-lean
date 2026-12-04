/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.AnonymousReserveRegular

/-! # Checks for the regular-class sharpness of `π²/6` -/

open MeasureTheory Filter Real
open scoped ENNReal
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

example : sSup regularRatios = ENNReal.ofReal (π ^ 2 / 6) := sSup_regularRatios

/-- A concrete grid on `[2, 10]`. -/
private noncomputable def grid210 : ReserveGrid := ⟨2, 10, by norm_num, by norm_num⟩

example : (∀ n, anonymousPricingBenchmark (grid210.lawFin n) ≤ 1) ∧
    ENNReal.ofReal (π ^ 2 / 6 - (grid210.a - 1) - 1 / grid210.b) ≤
      liminf (fun n => anonymousReserveBenchmark (grid210.lawFin n)) atTop :=
  ⟨fun n => grid210.anonymousPricingBenchmark_lawFin_le_one n,
    grid210.le_liminf_anonymousReserveBenchmark⟩

-- Every bidder of the grid is regular.
example (n : ℕ) (i : Fin (ReserveGrid.gridIndexBound n + 1)) : IsRegular (grid210.lawFin n i) :=
  grid210.lawFin_isRegular n i

-- The i.i.d. witness is irregular, so the regular lower bound needs its own construction.
example : ¬ IsRegular (witnessLaw 1) := not_isRegular_witnessLaw_one
