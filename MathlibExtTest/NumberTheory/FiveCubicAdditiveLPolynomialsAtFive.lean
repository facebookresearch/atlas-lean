/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FiveCubicAdditiveLPolynomialsAtFive

import Mathlib

example : (∑ x : ZMod 5, ZMod.stdAddChar (x ^ 3 + 3 * x)) = (Real.sqrt 5 : ℂ) := by
  exact MetaMathlibExt.five_cubic_additive_l_polynomials_at_five.2.2.1 3
