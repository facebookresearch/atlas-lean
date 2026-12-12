/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.EqualWidthToggleConfusion
import Mathlib.Tactic

/-! # Width and separation of two equal-window inversions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2 and error models, pp. 132–134. Vadhan measures the fraction of coordinates where words disagree. The equal-window toggle channel and its width-separation ambiguity are proved here. -/

namespace EqualWidthToggleConfusionTest
open MathlibExt.InformationTheory.EqualWidthToggleConfusion
example : mask 2 3 5=mask 2 5 3 ∧ (mask 2 3 5).card=6 := by decide
end EqualWidthToggleConfusionTest
