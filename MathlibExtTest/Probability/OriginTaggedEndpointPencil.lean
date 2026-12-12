/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OriginTaggedEndpointPencil
import Mathlib.Tactic

/-! # Origin tags for paired endpoint observations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transition matrices, p. 36. Vadhan represents one-step walks by transition matrices. The two-view origin-tag experiment and its identification criterion are derived here. -/

namespace OriginTaggedEndpointPencilTest
open MathlibExt.Probability.OriginTaggedEndpointPencil
example (w : Bool → ℝ) : tagged (1 : Matrix Bool Bool ℝ) 1 w = Matrix.diagonal w := by
  simp [tagged]
end OriginTaggedEndpointPencilTest
