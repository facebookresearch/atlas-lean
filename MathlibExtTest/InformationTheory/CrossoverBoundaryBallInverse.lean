/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CrossoverBoundaryBallInverse
import Mathlib.Tactic

/-! # Identifying a crossover boundary signature

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.7, two-secret answers, pp. 162–163. Vadhan asks about an oracle that may choose either secret. The switch-budget support experiment and its inverse are proved here. -/

namespace CrossoverBoundaryBallInverseTest
open MathlibExt.InformationTheory.CrossoverBoundaryBallInverse
example : changes 3 (fun i ↦ decide (i=1))=({0,1} : Finset ℕ) := by decide
end CrossoverBoundaryBallInverseTest
