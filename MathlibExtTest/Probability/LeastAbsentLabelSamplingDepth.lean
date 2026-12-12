/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LeastAbsentLabelSamplingDepth
import Mathlib.Tactic

/-! # Identifiability from the first missing sample label

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent finite sampling, pp. 24–25. Vadhan studies repeated independent samples. The least-absent readout and its exact depth of identifiability are proved here. -/

open MathlibExt.Probability.LeastAbsentLabelSamplingDepth
namespace LeastAbsentLabelSamplingDepthTest
example : cover 0 0 (fun i ↦ Fin.elim0 i) 1 (1/3)=0 := by simp [cover]
end LeastAbsentLabelSamplingDepthTest
