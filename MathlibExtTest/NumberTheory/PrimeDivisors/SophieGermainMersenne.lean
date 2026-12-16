/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeDivisors.SophieGermainMersenne

example : 47 ∣ mersenne 23 := (Nat.sophie_germain_factor_of_mersenne (p := 23) (by decide)
  (by decide)).1.mpr (by decide)
example : ¬15 ∣ mersenne 7 := fun h ↦ (by decide : ¬(15 : ℕ).Prime)
  ((Nat.sophie_germain_factor_of_mersenne (p := 7) (by decide) (by decide)).1.mp h)
