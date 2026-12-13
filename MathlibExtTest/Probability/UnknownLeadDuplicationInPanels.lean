/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UnknownLeadDuplicationInPanels
import Mathlib.Tactic

/-! # Heterogeneous lead duplication in three-seat majorities

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, independent majority repetitions, pp. 22–23. Vadhan repeats independent decisions and takes their majority. Here the named lead can take over the panel at an unknown lead-specific rate. -/

namespace UnknownLeadDuplicationInPanelsTest
open MathlibExt.Probability.UnknownLeadDuplicationInPanels

example : readout (1/2) (-1/2) (1/2) (1/4)=13/32 := by norm_num [readout]

end UnknownLeadDuplicationInPanelsTest
