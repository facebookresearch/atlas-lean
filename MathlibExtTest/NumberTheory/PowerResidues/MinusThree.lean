/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PowerResidues.MinusThree

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

example : IsSquare (-3 : ZMod 7) := (ZMod.minus_three_and_cubic_roots 7 (by decide)).2.mpr rfl
example : ¬IsSquare (-3 : ZMod 5) := fun h ↦ (by decide : ¬5 % 3 = 1)
  ((ZMod.minus_three_and_cubic_roots 5 (by decide)).2.mp h)
