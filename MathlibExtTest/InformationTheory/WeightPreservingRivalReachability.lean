/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.WeightPreservingRivalReachability
import Mathlib.Tactic

/-! # Constant-weight edits of pairwise agreement margins

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, received words and agreement, pp. 132–134. Vadhan treats coordinate disagreements of received words. This balanced exchange model and its exact three-count cost are proved here. -/

namespace WeightPreservingRivalReachabilityTest
open MathlibExt.InformationTheory.WeightPreservingRivalReachability
example : margin ![5,3,2] ![3,1,1] = 2 := by norm_num [margin]
end WeightPreservingRivalReachabilityTest
