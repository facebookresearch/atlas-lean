/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.UnitGroupTypesOfTheTwentyOneModuliOfTotient144

open MetaMathlibExt

example : Nonempty (((j : Fin 4) → Multiplicative (ZMod ((![1, 2, 2, 36] : Fin 4 → ℕ) j)))
    ≃* (ZMod 540)ˣ) := by
  obtain ⟨i, hi, h⟩ := (unit_group_types_of_totient_144 540).1 (by decide +kernel)
  fin_cases i <;> first | exact h | contradiction
