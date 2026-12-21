/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.StrictBlockSurplus

/-! # Strict boundary and phase-sensitive residuals -/

namespace CSLibExtTest.StrictSurplusCases

open StrictBlockSurplus

-- 00011 is accepted; a one-zero pump-down at the beginning leaves equality, not surplus.
example : [false,false,false,true,true] ∈ lang ∧ [false,false,true,true] ∉ lang :=
  ⟨⟨3,2,by decide,rfl⟩,pump_down.1 2 [] [false] [false,false,true,true] rfl (by decide)
    (by decide)⟩

-- A nonempty left block with no right block is allowed, while malformed order is fatal even
-- with excess total zeros. A stale zero balance is never restored by more zeros in phase two.
example : counter.eval [false,false] = .inl 2 ∧ counter.eval [false,false,true,false] = .inr 0 ∧
    counter.eval [false,true,false,false] = .inr 0 := by decide

-- Both states currently accept, with identical credit; continuation by zero separates them.
example : counter.evalFrom (.inl 3) [false] = .inl 4 ∧
    counter.evalFrom (.inr 3) [false] = .inr 0 := by decide

example : ¬∀ v, counter.evalFrom (.inl 3) v ∈ counter.accept ↔
    counter.evalFrom (.inr 3) v ∈ counter.accept :=
  fun h => Sum.inl_ne_inr ((residuals.2.2 _ _).mp h)

end CSLibExtTest.StrictSurplusCases
