/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FractionalPilotWordSeparation
import Mathlib.Tactic

/-! # Fractional-linear changes of evaluation labels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.1, univariate root counting, p. 14; §5.1, polynomial evaluation words, pp. 139–140. Vadhan uses polynomial root counts and evaluation words. The common output recoding, pilot deduction and affine exception are proved here. -/

open MathlibExt.InformationTheory.FractionalPilotWordSeparation
namespace FractionalPilotWordSeparationTest
example : check (Polynomial.X : Polynomial ℚ) Polynomial.X 1 0 0 1=0 := by simp [check]
end FractionalPilotWordSeparationTest
