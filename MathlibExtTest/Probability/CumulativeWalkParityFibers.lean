/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CumulativeWalkParityFibers
import Mathlib.Tactic

/-! # Calibration from parity of all visited states

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transition matrices, p. 36. Vadhan represents walk transitions by a matrix. The cumulative sign observations and the exceptional geometric family are derived here. -/

namespace CumulativeWalkParityFibersTest
open MathlibExt.Probability.CumulativeWalkParityFibers

example (n : ℕ) : parity (1/2) (1/4) (1/4) n = parity (1/2) (3/4) (3/4) n := by
  have h := classify (1/2) (1/4) (1/4) (1/2) (3/4) (3/4)
  exact h.2.mp (h.1.mpr ⟨rfl, Or.inr (by norm_num)⟩) n

end CumulativeWalkParityFibersTest
