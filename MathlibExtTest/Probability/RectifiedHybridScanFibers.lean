/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RectifiedHybridScanFibers
import Mathlib.Tactic

/-! # Coordinate ranges from opposing rectified scans

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.3, telescoping hybrids, p. 226. Vadhan uses signed differences along a hybrid chain. The inverse from clipped directional scans is proved here. -/

namespace RectifiedHybridScanFibersTest
open MathlibExt.Probability.RectifiedHybridScanFibers

example : traces 2 1 (-3) = traces 2 1 (-2) ∧ traces 2 1 (-1) ≠ traces 2 1 (-2) := by
  norm_num [traces]

end RectifiedHybridScanFibersTest
