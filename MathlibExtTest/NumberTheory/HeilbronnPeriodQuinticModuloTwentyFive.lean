/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HeilbronnPeriodQuinticModuloTwentyFive

import Mathlib

open Finset

example (a : (ZMod 25)ˣ) :
    let H (t : ZMod 25) := ∑ j : Fin 4, ZMod.stdAddChar (t * ((j.val + 1 : ℕ) : ZMod 25) ^ 5)
    H a = H 1 ↔ (a : ZMod 25) ∈ ({1, 7, 18, 24} : Finset (ZMod 25)) := by
  have h := MetaMathlibExt.heilbronn_period_quintic_modulo_twenty_five.2.2.2.1 a 1
  simpa only [div_one, Units.val_one] using h
