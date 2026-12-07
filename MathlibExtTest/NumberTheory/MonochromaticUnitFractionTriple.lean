/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.MonochromaticUnitFractionTriple

open MathlibExt.NumberTheory.MonochromaticUnitFractionErdosProblem303Wanted

-- For colouring by parity, 6, 24 and 8 are distinct even denominators and 4/24 = 1/24 + 3/24.
example :
    let colour : ℕ → Fin 2 := fun n => ⟨n % 2, Nat.mod_lt _ (by decide)⟩
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      colour a = colour b ∧ colour a = colour c ∧ (1 : ℚ) / a = 1 / b + 1 / c := by
  refine ⟨6, 24, 8, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_⟩
  norm_num

-- The client needs only the public statement, not the definition's body.
example : monochromaticUnitFractionTriple := monochromaticUnitFractionTriple_holds
