/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.MobiusInverse

/-!
# Tests for the inverse of a Möbius transformation

The inversion `z ↦ 1 / z` (`a = 0`, `b = c = 1`, `d = 0`) is its own inverse off `0`, and the
Cayley-type map `z ↦ (z - 1) / (z + 1)` is inverted by `w ↦ (w + 1) / (-w + 1)`.
-/

namespace MathlibExtTest.Analysis.Complex.MobiusInverse

open MetaMathlibExt Set

example (z : ℂ) (hz : z ≠ 0) : (0 * ((0 * z + 1) / (1 * z + 0)) - 1) /
    (-1 * ((0 * z + 1) / (1 * z + 0)) + 0) = z :=
  (mobius_bijOn_and_invOn (a := 0) (b := 1) (c := 1) (d := 0) one_ne_zero (by norm_num)).2.2.1
    (by simpa using hz)

example (w : ℂ) (hw : w ≠ 1) :
    (1 * ((1 * w - -1) / (-1 * w + 1)) + -1) / (1 * ((1 * w - -1) / (-1 * w + 1)) + 1) = w :=
  (mobius_bijOn_and_invOn (a := 1) (b := -1) (c := 1) (d := 1) one_ne_zero (by norm_num)).2.2.2
    (by simpa using hw)

end MathlibExtTest.Analysis.Complex.MobiusInverse
