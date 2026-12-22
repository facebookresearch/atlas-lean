/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DyadicConductorOfTheQuarticPeriodOrderAtSeventeen

example : ∃ n : ℤ, n = 2 ∧ (4913 : ℤ) * n ^ 2 = 19652 := by
  exact ⟨2, rfl, by decide⟩

example : ∃ z : NumberField.RingOfIntegers (CyclotomicField 17 ℚ), IsPrimitiveRoot z 17 := by
  obtain ⟨z, h, _⟩ := MetaMathlibExt.dyadic_conductor_of_the_quartic_period_order_at_seventeen
  exact ⟨z, h⟩
