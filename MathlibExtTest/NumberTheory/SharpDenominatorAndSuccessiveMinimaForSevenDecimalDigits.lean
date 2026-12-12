/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SharpDenominatorAndSuccessiveMinimaForSevenDecimalDigits

example : ¬∃ a : ℕ, a.Coprime 1000 ∧
    7197183 * 1000 ≤ 10000000 * a ∧ 10000000 * a < 7197184 * 1000 := by
  rintro ⟨a, h, L, U⟩
  have F := MetaMathlibExt.sharp_denominator_and_successive_minima_for_seven_decimal_digits
  have W := (F.2.2.2.2.2.2 a 1000 (by decide) (by decide) h).mp ⟨L, U⟩
  omega
