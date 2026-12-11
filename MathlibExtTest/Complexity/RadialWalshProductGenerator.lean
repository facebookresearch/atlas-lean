/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RadialWalshProductGenerator
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open scoped symmDiff

example (n : ℕ) (a : ℝ) (U : Finset (Fin n)) (nonempty : U.Nonempty) :
    (∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
      if S ∆ T = U then a^S.card * (-a)^T.card else 0) = 0 := by
  have h := (radial_walsh_product_generator n a (-a) U).2
  simpa [card_ne_zero.mpr nonempty] using h
