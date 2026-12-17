/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EllipticCyclicNineModFive

open SteinCurveFive

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

-- Both a listed affine solution and the order of the distinguished point.
example : curve.Equation 0 4 := (affine_points 0 4).mpr (by decide)
example : addOrderOf generator = 9 := card_and_generator_order.2.1
example : (9 : ℕ) • generator = 0 := by
  rw [← card_and_generator_order.2.1]; exact addOrderOf_nsmul_eq_zero _
