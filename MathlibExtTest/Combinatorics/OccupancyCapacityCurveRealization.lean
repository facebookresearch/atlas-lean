/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.OccupancyCapacityCurveRealization
import Mathlib.Tactic

/-! # Realizability of aggregate bucket capacity curves

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, dictionary hash tables, pp. 66–67. Vadhan discusses collisions and storage in finite hash tables. The common-capacity readout, inverse multiplicities and realization are proved here. -/

open MathlibExt.Combinatorics.OccupancyCapacityCurveRealization
namespace OccupancyCapacityCurveRealizationTest
-- Two buckets with loads one and three contribute three at capacity two.
example : retained (fun b : Bool ↦ if b then 1 else 3) 2=3 := by decide
end OccupancyCapacityCurveRealizationTest
