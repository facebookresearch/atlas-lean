/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.HammingSyndromeBitCost

open Cslib.CodingTheory.LinearCode.HammingScan

private def H : Matrix (Fin 4) (Fin 15) (ZMod 2) := fun i j ↦
  if (j.val + 1).testBit i.val then 1 else 0

-- The all-ones word is a codeword. Corrupt its twelfth position; the decoder must
-- return the nonzero codeword, not merely clear the received word.
example : let c : Fin 15 → ZMod 2 := fun _ ↦ 1
    countedDecode H (c + Pi.single 11 1) = (c, 161) := by decide +kernel

-- A clean zero and a single error in position fifteen incur different scan charges;
-- in both cases all 15 labels are compared in the second pass.
example : countedDecode H 0 = (0, 105) ∧
    countedDecode H (Pi.single 14 1) = (0, 109) := by decide +kernel

-- With repeated columns a single nonzero syndrome can match both positions.
private def dup : Matrix (Fin 1) (Fin 2) (ZMod 2) := fun _ _ ↦ 1
example : (countedDecode dup (Pi.single 0 1)).1 = Pi.single 1 1 := by decide +kernel
