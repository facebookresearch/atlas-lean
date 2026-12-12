/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LocalCircleCharacterWorkedPhases

open MetaMathlibExt PadicInt

example [Fact (Nat.Prime 7)] (a : ℤ_[7]) (A : a ^ 2 = 2) (H : toZModPow 1 a = 3) :
    toZModPow 3 a = 108 := (local_circle_character_worked_phases.2.2.2.2 a A H).1
