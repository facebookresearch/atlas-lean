/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CubicCharacterModulusAndPointCountsAtEleven

import Mathlib

open Finset

example :
    let N := 1 + (univ.filter fun v : ZMod 11 × ZMod 11 ↦ v.2 ^ 2 = v.1 ^ 3 + v.1 + 4).card
    (11 + 1 : ℤ) - N = 3 := by
  have h := MetaMathlibExt.cubic_character_modulus_and_point_counts_at_eleven.2.2.2.2.2.1
  have c : 1 + (univ.filter fun v : ZMod 11 × ZMod 11 ↦ v.2 ^ 2 = v.1 ^ 3 + v.1 + 4).card = 9 := h
  exact (congrArg (fun n : ℕ ↦ (11 + 1 : ℤ) - n) c).trans (by norm_num)
