/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.BinaryGolay

open Cslib.CodingTheory.Golay

-- All words with at most three nonzero coordinates decode to the zero codeword.
example (y : Fin 23 → ZMod 2) (hy : hammingNorm y ≤ 3) (c : binaryGolay)
    (hc : hammingDist y c.val ≤ 3) : c = 0 := by
  have h := binaryGolay_perfect.2 y
  exact h.unique hc (by simpa [hammingDist_zero_right] using hy)
