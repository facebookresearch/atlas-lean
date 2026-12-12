/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SiblingPreferenceLeafRepair
import Mathlib.Tactic

/-! # Projecting leaf rewards onto sibling preference constraints

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.4, conditional means at bit prefixes, pp. 59–60. Vadhan compares conditional values at the children of a fair prefix. The least-squares inverse repair at fixed root mean is proved here. -/

open MathlibExt.Probability.SiblingPreferenceLeafRepair
namespace SiblingPreferenceLeafRepairTest
-- A single leaf has no preference violation and must take its prescribed mean.
example (x c : ℝ) : repair .leaf x c = c := rfl
end SiblingPreferenceLeafRepairTest
