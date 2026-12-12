/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PooledPrefixSecondLabels
import Mathlib.Tactic

/-! # Two deadlines for exact finite random labels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.5, Problem 2.2, changing the random-choice model, p. 41. Vadhan asks about simulating finite random choices. The two-deadline fairness distinction, sharp counts and attaining tapes are proved here. -/

namespace PooledPrefixSecondLabelsTest
open MathlibExt.Probability.PooledPrefixSecondLabels
example : pooled 2 2 3 1 ∧ ¬pooled 2 2 3 2 := by
  constructor
  · apply Function.Embedding.nonempty_of_card_le; decide
  · rintro ⟨e⟩; have h := Fintype.card_le_of_embedding e; norm_num at h
end PooledPrefixSecondLabelsTest
