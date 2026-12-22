/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CategoricalThreeDrawPlurality
import Mathlib.Tactic

/-! # Categorical plurality and collision concentration

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, repetition and voting, pp. 22–23; §4.1.1, Definition 4.7, p. 85. Vadhan discusses repeated binary votes and defines pair collision probability. The categorical three-draw rule and its concentration characterization are proved here. -/

open MathlibExt.Probability.CategoricalThreeDrawPlurality
namespace CategoricalThreeDrawPluralityTest
-- Three distinct labels retain the first; repeating a later label overrides it.
example : ballot 1 2 3=1 ∧ ballot 1 2 2=2 := by decide
end CategoricalThreeDrawPluralityTest
