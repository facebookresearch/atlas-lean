/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FlatTwinBatchDisagreement
import Mathlib.Tactic

/-! # Flat disagreement across duplicate two-draw batches

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, independent repetitions, pp. 22–23. Vadhan repeats independent trials. Here a label is reported for presence in exactly one of two independent batches, regardless of the other labels. -/

namespace FlatTwinBatchDisagreementTest
open MathlibExt.Probability.FlatTwinBatchDisagreement

example : badge (2/5) = badge (1/5) ∧ badge (1/4) ≠ badge (1/5) := by norm_num [badge]

end FlatTwinBatchDisagreementTest
