/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Numerical.FloatModelFMA

/-! Bit-level regression cases and a rational-value client for core binary64 fused multiply-add. -/

namespace Float.Model

open Cslib.Algorithms.Lean.FloatingPoint

-- (1 + 2⁻⁵²)(1 - 2⁻⁵²) - 1 = -2⁻¹⁰⁴. Rounding the product first gives 1 instead.
example : (fma (ofBits 0x3ff0000000000001) (ofBits 0x3feffffffffffffe)
    (ofBits 0xbff0000000000000)).toBits = 0xb970000000000000 := by decide +kernel

-- 1 · 1 + 2⁻⁵³ is a midpoint with an even lower neighbor, 1.
example : (fma (ofBits 0x3ff0000000000000) (ofBits 0x3ff0000000000000)
    (ofBits 0x3ca0000000000000)).toBits = 0x3ff0000000000000 := by decide +kernel

-- (1 + 2⁻⁵²) · 1 + 2⁻⁵³ is a midpoint with an even upper neighbor, 1 + 2 · 2⁻⁵².
example : (fma (ofBits 0x3ff0000000000001) (ofBits 0x3ff0000000000000)
    (ofBits 0x3ca0000000000000)).toBits = 0x3ff0000000000002 := by decide +kernel

-- The least positive subnormal times 2⁵², plus negative zero, is the least positive normal.
example : (fma (ofBits 0x0000000000000001) (ofBits 0x4330000000000000)
    (ofBits 0x8000000000000000)).toBits = 0x0010000000000000 := by decide +kernel

-- The least positive subnormal plus the largest positive subnormal is the least normal.
example : (fma (ofBits 0x0000000000000001) (ofBits 0x3ff0000000000000)
    (ofBits 0x000fffffffffffff)).toBits = 0x0010000000000000 := by decide +kernel

-- If M is the largest finite number, 2M - M is M, although 2M alone would overflow.
example : (fma (ofBits 0x4000000000000000) (ofBits 0x7fefffffffffffff)
    (ofBits 0xffefffffffffffff)).toBits = 0x7fefffffffffffff := by decide +kernel

-- A signed-zero multiplier discards the product and preserves the nonzero addend.
example : (fma (ofBits 0x0000000000000001) (ofBits 0x8000000000000000)
    (ofBits 0x8010000000000000)).toBits = 0x8010000000000000 := by decide +kernel

-- A zero first operand also preserves the sign and value of the nonzero addend.
example : (fma (ofBits 0x0000000000000000) (ofBits 0x0000000000000001)
    (ofBits 0x8010000000000000)).toBits = 0x8010000000000000 := by decide +kernel

-- At (1, 1, 2⁻⁵³) the theorem applies to rational witnesses of actual core bit patterns.
example : (fma (ofBits 0x3ff0000000000000) (ofBits 0x3ff0000000000000)
    (ofBits 0x3ca0000000000000)).toRat? = some (fl 53 ((1 : Rat) + 2 ^ (-53 : Int))) := by
  have h := toRat?_fma (ofBits 0x3ff0000000000000) (ofBits 0x3ff0000000000000)
    (ofBits 0x3ca0000000000000) 1 1 ((2 : Rat) ^ (-53 : Int))
    (by rw [toRat?_eq]; decide +kernel) (by rw [toRat?_eq]; decide +kernel)
    (by rw [toRat?_eq]; decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [one_mul] using h

end Float.Model
