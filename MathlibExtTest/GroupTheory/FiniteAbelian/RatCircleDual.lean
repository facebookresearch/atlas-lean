/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FiniteAbelian.RatCircleDual
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

-- The bound applied to a cyclic group, through the public importing-client API.
example : Nat.card (ZMod 6 →+ AddCircle (1 : ℚ)) ≤ 6 := by
  simpa using AddCircle.natCard_addMonoidHom_le (ZMod 6)

-- The bound applied to a product of cyclic groups.
example : Nat.card (ZMod 2 × ZMod 3 →+ AddCircle (1 : ℚ)) ≤ 6 := by
  simpa using AddCircle.natCard_addMonoidHom_le (ZMod 2 × ZMod 3)

-- The exact statement, for an arbitrary finite abelian group.
example (X : Type*) [AddCommGroup X] [Finite X] :
    Nat.card (X →+ AddCircle (1 : ℚ)) ≤ Nat.card X :=
  AddCircle.natCard_addMonoidHom_le X

-- The finiteness instance, found by instance search for a cyclic group.
example : Finite (ZMod 6 →+ AddCircle (1 : ℚ)) := inferInstance
