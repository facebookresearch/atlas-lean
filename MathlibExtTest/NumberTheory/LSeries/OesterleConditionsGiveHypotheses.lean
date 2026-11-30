/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleConditionsGiveHypotheses

/-! Tests for `MathlibExt.NumberTheory.LSeries.OesterleConditionsGiveHypotheses`. -/

open MetaMathlibExt MetaMathlibExt.OesterleFundamentalIdentity

namespace OesterleConditionsGiveHypothesesTest

#check @oesterle_conditions_give_hypotheses

/-- The function `(s - 1)³` has a zero of order at least `3` at `s = 1`, and the conclusion gives
its factorization. -/
example : ∃ F₁ : ℂ → ℂ, Differentiable ℂ F₁ ∧ ∀ s : ℂ, (s - 1) ^ 3 = (s - 1) ^ 3 * F₁ s :=
  ⟨fun _ => 1, differentiable_const _, fun s => by ring⟩

end OesterleConditionsGiveHypothesesTest
