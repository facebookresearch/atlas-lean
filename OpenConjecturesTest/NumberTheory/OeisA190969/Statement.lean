/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import OpenConjectures.NumberTheory.OeisA190969.Statement
import Mathlib.Tactic.NormNum

open OpenConjectures.NumberTheory.OeisA190969

/-- Literal sequence values detect indexing, coefficient and sign errors. -/
example : a 0 = 0 := by decide +kernel
example : a 1 = 1 := by decide +kernel
example : a 2 = 5 := by decide +kernel
example : a 3 = 17 := by decide +kernel
example : a 7 = -287 := by decide +kernel

/-- Source-domain instances exercise the claim and excluded boundaries. -/
example : modularSum 3 2 = 0 := by decide +kernel
example : modularSum 7 2 = 0 := by decide +kernel
example : modularSum 11 3 = 0 := by decide +kernel
example : IsUnit (((-4096 : ℤ) : ZMod (3 ^ 2)) ^ 2) :=
  denominator_isUnit 3 2 2 (by decide +kernel) (by decide +kernel)
example : ¬ IsUnit ((4096 : ℕ) : ZMod (2 ^ 2)) := by
  rw [ZMod.isUnit_iff_coprime]
  decide +kernel
example (h : squareModulusCongruence) : modularSum 3 2 = 0 :=
  h 3 (by decide +kernel) (by decide +kernel)
example (h : cubeModulusCongruence) : modularSum 11 3 = 0 :=
  h 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
