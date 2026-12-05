/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PowerWeightedZeroSumPairs

/-! # Cube-weighted pairs modulo seven -/

namespace MetaMathlibExt

set_option quotPrecheck false in
local notation "davenportSet" R:max M:max A:max => {k : ℕ | 0 < k ∧ ∀ x : Fin k → M,
  ∃ I : Finset (Fin k), I.Nonempty ∧
    ∃ a : Fin k → R, (∀ i ∈ I, a i ∈ A) ∧ ∑ i ∈ I, a i • x i = 0}

example : 2 ∉ davenportSet (ZMod 7) (ZMod 7)
    {x : ZMod 7 | ∃ u : ZMod 7, IsUnit u ∧ x = u ^ 3} :=
  davenport_unit_pow_ge_three (k := 3) (by decide) (by decide) (by decide)

-- The nonzero cubes modulo seven are exactly 1 and −1. No nonempty
-- subsum of the pair (1,2) can vanish with either sign at each position.
example : ∀ u : ZMod 7, u ≠ 0 → u ^ 3 = 1 ∨ u ^ 3 = -1 := by decide

example : ∀ a b : ZMod 7, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
    a ≠ 0 ∧ b * 2 ≠ 0 ∧ a + b * 2 ≠ 0 := by decide

end MetaMathlibExt
