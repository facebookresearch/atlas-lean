/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import MathlibExt.Combinatorics.Enumerative.ParkingFunctionValleyPlateau

open MetaMathlibExt

set_option quotPrecheck false in
local notation "statEnc" n:max f:max => fun i : Fin (n - 1) =>
  compare (f ⟨i.val, by have := i.isLt; omega⟩) (f ⟨i.val + 1, by have := i.isLt; omega⟩)

private def singleValley : Fin 4 → Fin 4 := ![0, 3, 1, 2]

-- The theorem includes the case where b = c.
example : ¬ (∀ g : Fin 4 → Fin 4, IsParkingFunction 4 g →
    statEnc 4 g = statEnc 4 singleValley → g = singleValley) := by
  intro huniq
  have h := unique_statEnc_valley_plateau_eq_one 4 singleValley (by decide +kernel) huniq
    1 2 2 3 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 2 (by decide) (by decide)
  exact (by decide : (singleValley 2).val ≠ 0) h

private def doubleValley : Fin 5 → Fin 5 := ![0, 3, 1, 1, 2]

-- Lowering a two-element plateau preserves its internal tie.
example : ¬ (∀ g : Fin 5 → Fin 5, IsParkingFunction 5 g →
    statEnc 5 g = statEnc 5 doubleValley → g = doubleValley) := by
  intro huniq
  have h := unique_statEnc_valley_plateau_eq_one 5 doubleValley (by decide +kernel) huniq
    1 2 3 4 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 3 (by decide) (by decide)
  exact (by decide : (doubleValley 3).val ≠ 0) h
