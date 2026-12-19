/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.SerialRecoveryOfTornTapeSwapsWithASelectiveJournal
meta import CSLibExt.Computability.Machines.SerialRecoveryOfTornTapeSwapsWithASelectiveJournal

import Mathlib.Tactic
open TornSwaps

private def donor (i : Fin 2) : Fin 4 := ⟨i.val,by omega⟩
private def lost (i : Fin 2) : Fin 4 := ⟨i.val+2,by omega⟩
example : ¬ ∃ x y : Fin 2 → Bool,
    repair donor lost (Equiv.refl _) x = repair donor lost (Equiv.swap 0 1) y := by decide +kernel
