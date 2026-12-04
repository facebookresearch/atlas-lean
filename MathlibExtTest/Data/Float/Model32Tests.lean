/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.Float.Model32

/-!
# Concrete checks for binary32 values

The bit patterns and expected rationals are specified independently of the decoder. The two
halfway sums check that rounding selects the even significand in either direction.
-/

open Float32.Model (add ofBits toRat?_eq)

example : (ofBits 0x00000000).toRat? = some 0 := by
  rw [toRat?_eq]
  decide +kernel

example : (ofBits 0x80000000).toRat? = some 0 := by
  rw [toRat?_eq]
  decide +kernel

example : (ofBits 0x80000001).toRat? = some (-(2 : ℚ) ^ (-149 : ℤ)) := by
  rw [toRat?_eq]
  decide +kernel

example : (ofBits 0x7f800000).toRat? = none := by
  rw [toRat?_eq]
  decide +kernel

example : (ofBits 0x7fc00000).toRat? = none := by
  rw [toRat?_eq]
  decide +kernel

-- The largest and smallest positive subnormals sum to the least positive normal.
example : (add (ofBits 0x007fffff) (ofBits 0x00000001)).toRat? = some ((2 : ℚ) ^ (-126 : ℤ)) := by
  rw [toRat?_eq]
  decide +kernel

-- At 1 + 2⁻²⁴, the even significand is the lower one.
example : (add (ofBits 0x3f800000) (ofBits 0x33800000)).toRat? = some 1 := by
  rw [toRat?_eq]
  decide +kernel

-- At 1 + 2⁻²³ + 2⁻²⁴, the even significand is the upper one.
example : (add (ofBits 0x3f800001) (ofBits 0x33800000)).toRat? = some (1 + (2 : ℚ) ^ (-22 : ℤ)) := by
  rw [toRat?_eq]
  decide +kernel
