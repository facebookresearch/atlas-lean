/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LastDigitAffineCycles

open MetaMathlibExt Function

example (b : ZMod 9) (hb : ¬3 ∣ b.val) (m : ZMod 3) (x : ZMod 9) :
    minimalPeriod (fun y : ZMod 9 ↦ (1 + 3 * (m.val : ZMod 9)) * y + b) x = 9 := by
  obtain ⟨_, _, _, rows, _⟩ :=
    cycle_types_of_prime_power_affine_permutations_with_a_last_digit_multiplier
      3 0 (by decide) (by decide)
  exact ((rows 0 (by decide)).1 m b x (one_dvd _) hb)
