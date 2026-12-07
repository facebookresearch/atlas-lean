/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OeisConjecturesLatticeCountEqGenFun

open MathlibExt.NumberTheory.OeisConjecturesWanted

namespace MathlibExtTest.NumberTheory.OeisConjecturesLatticeCountEqGenFun

-- The four points `(±1, 0)`, `(0, ±1)` of `ℓ¹` norm one in the square `[-1, 1]²`.
example : latticeCountEq 2 1 1 = 4 := by decide +kernel

-- With `k = 0` the cube is the origin, so the generating function is `1`.
example (m : ℕ) : PowerSeries.mk (fun n => (latticeCountEq m 0 n : ℚ)) = 1 := by
  simpa using latticeCountEq_genFun m 0

-- The coefficient of `X¹` in the `m = 3`, `k = 1` series counts the six unit vectors.
example : PowerSeries.coeff 1 (PowerSeries.mk (fun n => (latticeCountEq 3 1 n : ℚ))) = 6 := by
  rw [PowerSeries.coeff_mk]
  have : latticeCountEq 3 1 1 = 6 := by decide +kernel
  simp [this]

end MathlibExtTest.NumberTheory.OeisConjecturesLatticeCountEqGenFun
