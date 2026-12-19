/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FiniteGridWitnessProbeDegree
import Mathlib.Tactic

/-! # Finite-grid reciprocal witness estimation

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.3, DNF occurrences and multiplicities, pp. 29–30. Vadhan uses assignment-witness pairs for approximate counting. The exact degree and probe threshold for a signed reciprocal charge on a supplied grid are proved here. -/

namespace FiniteGridWitnessProbeDegreeTest
open MathlibExt.Probability.FiniteGridWitnessProbeDegree
example : attainable 1 ((1-Polynomial.X)*Polynomial.C (3:ℝ)+Polynomial.X*Polynomial.C 1) :=
  attainable.step (attainable.leaf 3) (attainable.leaf 1)
end FiniteGridWitnessProbeDegreeTest
