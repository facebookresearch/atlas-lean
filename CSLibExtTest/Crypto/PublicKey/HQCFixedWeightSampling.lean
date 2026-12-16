/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.HQCFixedWeightSampling

/-! # Tests for `CSLibExt.Crypto.PublicKey.HQCFixedWeightSampling` -/

namespace CSLibExtTest.Crypto.PublicKey.HQCFixedWeightSampling

open Cslib.Crypto.HQC

/-- Distinct candidates are kept: with `n = 10` and `b = 4`, the words `15, 0, 3` give the
candidates `0 + ⌊150/16⌋ = 9`, `1 + 0 = 1` and `2 + ⌊24/16⌋ = 3`. -/
example : fixedWeightSupport 10 4 [15, 0, 3] = [9, 1, 3] := by decide

/-- A collision is resolved by the index: with `n = 4` and `b = 1`, both words `1` give the
candidate `2` (at indices `0` and `1`); scanning downwards keeps `2` at index `1` and replaces the
candidate at index `0` by `0`. -/
example : fixedWeightSupport 4 1 [1, 1] = [0, 2] := by decide

/-- The vector of the collision example is the indicator of `{0, 2}` in `F₂^4`, of weight `2`. -/
example : fixedWeightVector 4 1 [1, 1] = ![1, 0, 1, 0] := by decide

example : hammingNorm (fixedWeightVector 4 1 [1, 1]) = 2 :=
  hammingNorm_fixedWeightVector (by decide) (by decide)

end CSLibExtTest.Crypto.PublicKey.HQCFixedWeightSampling
