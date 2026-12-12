/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FingerprintMergeDecisionLoss
import Mathlib.Tactic

/-! # Decision loss from merging membership fingerprints

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static dictionary example, pp. 66–67; §6.1.1, Definition 6.2, p. 169. Vadhan tests exact membership by inspecting the stored key. The lossy fingerprint classifier and its cost-sensitive merge law are derived here, not a property of that exact dictionary. -/

open MathlibExt.Probability.FingerprintMergeDecisionLoss
namespace FingerprintMergeDecisionLossTest
-- The respective hit/miss masses are 1/2 and 3/2. At price one the pooled decision
-- loses one unit relative to keeping the labels. At either extreme there is no loss.
example : loss 1 2 3 2 1=1 ∧ loss 1 2 3 2 0=0 ∧ loss 1 2 3 2 2=0 := by
  norm_num [loss,cost]
end FingerprintMergeDecisionLossTest
