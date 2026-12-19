/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FourthMomentOfASevenStepKloostermanPathAtEleven

import Mathlib

open Finset

example :
    let p11 : Fact (Nat.Prime 11) := ⟨by decide⟩
    letI primeForTest := p11
    let s : Finset (ZMod 11) := {1, 2, 3, 4, 5, 6, 7}
    (∑ a ∈ (univ.erase 0 : Finset (ZMod 11)), ∑ b ∈ (univ.erase 0 : Finset (ZMod 11)),
      ‖∑ x ∈ s, ZMod.stdAddChar (a * x + b * x⁻¹)‖ ^ 4) / (100 * 11 ^ 2) = 4627 / 6050 := by
  have h := MetaMathlibExt.fourth_moment_of_a_seven_step_kloosterman_path_at_eleven.2.2
  exact (congrArg (fun v : ℝ ↦ v / (100 * 11 ^ 2)) h).trans (by norm_num)
