/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ReciprocalSingletonPanelBifurcation
import Mathlib.Tactic

/-! # Equal readouts from reciprocal singleton panels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, independent repetitions, pp. 22–23. Vadhan repeats independent decisions and treats majority outcomes. The statistic here keeps exactly one positive response, not a majority. -/

namespace ReciprocalSingletonPanelBifurcationTest
open MathlibExt.Probability.ReciprocalSingletonPanelBifurcation

example : single (1/4) (2/5) = 9/20 ∧ single (2/5) (1/4) = 9/20 := by norm_num [single]

end ReciprocalSingletonPanelBifurcationTest
