/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.BlindGuessKeyRecovery

/-!
# Tests for blind-guess baseline for key recovery

Three keys over `Fin 3` give success rate `1 / 3` for both a constant and a
key-dependent permutation family, so the family is irrelevant to the blind guess.
Two keys over `Bool` give `1 / 2`. A corollary records positivity on `Fin 3`.
-/

namespace CSLibExtTest.ComputerScience.BlindGuessKeyRecovery

open Cslib.Crypto.KeyRecovery Cslib.Crypto.Framework

private def constFamily : Fin 3 → Equiv.Perm (Fin 2) := fun _ => Equiv.refl _

private def variedFamily : Fin 3 → Equiv.Perm (Fin 2) :=
  fun k => if k = 0 then Equiv.swap 0 1 else Equiv.refl _

private def boolFamily : Bool → Equiv.Perm (Fin 2) :=
  fun b => if b then Equiv.swap 0 1 else Equiv.refl _

example : keyRecoverySuccessRate
    (fun r : Fin 3 => OracleComp.done (X := Fin 2) (Y := Fin 2) r) constFamily = 1 / 3 := by
  rw [keyRecoverySuccessRate_blindGuess]
  simp [Fintype.card_fin]

example : keyRecoverySuccessRate
    (fun r : Fin 3 => OracleComp.done (X := Fin 2) (Y := Fin 2) r) variedFamily = 1 / 3 := by
  rw [keyRecoverySuccessRate_blindGuess]
  simp [Fintype.card_fin]

example : keyRecoverySuccessRate
    (fun r : Bool => OracleComp.done (X := Fin 2) (Y := Fin 2) r) boolFamily = 1 / 2 := by
  rw [keyRecoverySuccessRate_blindGuess]
  simp [Fintype.card_bool]

example (F : Fin 3 → Equiv.Perm (Fin 2)) : keyRecoverySuccessRate
    (fun r : Fin 3 => OracleComp.done (X := Fin 2) (Y := Fin 2) r) F = 1 / 3 := by
  rw [keyRecoverySuccessRate_blindGuess]
  simp [Fintype.card_fin]

example (F : Fin 3 → Equiv.Perm (Fin 2)) : 0 <
    keyRecoverySuccessRate
      (fun r : Fin 3 => OracleComp.done (X := Fin 2) (Y := Fin 2) r) F := by
  rw [keyRecoverySuccessRate_blindGuess]
  simp [Fintype.card_fin]

end CSLibExtTest.ComputerScience.BlindGuessKeyRecovery
