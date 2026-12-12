/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SaundersonEulerBrick
import Mathlib.Tactic.NormNum

open MathlibExt.NumberTheory

-- A second member of the family, with input triple (5,12,13).
example : IsEulerBrickWith 2035 828 3120 2197 3725 3228 := by
  have h : PythagoreanTriple 5 12 13 := by unfold PythagoreanTriple; decide
  convert saunderson_euler_brick (by decide : 0 < (5 : ℤ)) (by decide) (by decide) h using 1 <;>
    norm_num

#print axioms saunderson_euler_brick
#print axioms euler_brick_44_117_240
