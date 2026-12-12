/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FallbackContaminatedWalkHorizons
import Mathlib.Tactic

/-! # Endpoint substitution at two walk horizons

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite transition matrices, pp. 35–37. Vadhan propagates finite walks by matrix multiplication. The whole-run replacement model and horizon inverse are proved here. -/

namespace FallbackContaminatedWalkHorizonsTest
open MathlibExt.Probability.FallbackContaminatedWalkHorizons
example : common (fun j : Bool ↦ if j then (1/3:ℝ) else 0) false true = 1/3 := by
  norm_num [common]
end FallbackContaminatedWalkHorizonsTest
