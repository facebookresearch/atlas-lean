/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ParityFlatClockMeanRange
import Mathlib.Tactic

/-! # Delay range for clocks cancelling an alternating mode to third order

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.2, Theorem 4.17, p. 93. Vadhan considers walk sampling over multiple steps. The delay interval for a clock flattening the alternating mode is derived here. -/

namespace ParityFlatClockMeanRangeTest
open MathlibExt.Probability.ParityFlatClockMeanRange

-- At the first nonsymmetric-mean deadline, 5, the attainable interval is [5/4,15/4].
example : ∃ s, evenLaw 2 (5/4) s ∧ evenLaw 2 (5-5/4) (5^2-2*5*(5/4)+s) := by
  have h := (interval 2 (by decide) (5/4)).2 (by norm_num)
  norm_num at h ⊢; exact h

example : ¬ ∃ s, evenLaw 2 1 s ∧ evenLaw 2 (5-1) (5^2-2*5*1+s) := by
  intro h; have e := interval 2 (by decide) 1
  rcases h with ⟨s,h1,h2⟩; norm_num at e h2; exact e s h1 h2

end ParityFlatClockMeanRangeTest
