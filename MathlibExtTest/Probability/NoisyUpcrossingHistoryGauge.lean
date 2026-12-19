/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.NoisyUpcrossingHistoryGauge
import Mathlib.Tactic

/-! # Noisy histories of a directed switch

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transition matrices, p. 36. Vadhan describes walk evolution with transition probabilities. The marked-edge detector and its all-horizon ambiguity are derived here. -/

namespace NoisyUpcrossingHistoryGaugeTest
open MathlibExt.Probability.NoisyUpcrossingHistoryGauge

example (ns : List ℕ) : history (1/4) 0 (1/10) (1/2) ns = history (1/2) 0 (1/10) (3/8) ns := by
  have h := classify (1/4) 0 (1/10) (1/2) (1/2) 0 (1/10) (3/8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h.2.mpr (by norm_num) ns

end NoisyUpcrossingHistoryGaugeTest
