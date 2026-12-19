/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.QuadraticRatioPoleCollapse
import Mathlib.Tactic

/-! # Pole cancellation in a gain-distorted folded ratio

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.2.4, Construction 5.23, p. 148. Vadhan folds several polynomial evaluations into a code symbol. This meter divides their change by the current symbol and applies an unreported gain. -/

namespace QuadraticRatioPoleCollapseTest
open MathlibExt.InformationTheory.QuadraticRatioPoleCollapse

example : let x := meter 1 2 0 3 5; let y := meter 2 1 0 6 5
    x.1*y.2 = y.1*x.2 ∧ x.1 ≠ y.1 := by norm_num [meter]

end QuadraticRatioPoleCollapseTest
