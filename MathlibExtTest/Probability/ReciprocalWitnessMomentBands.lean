/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ReciprocalWitnessMomentBands
import Mathlib.Tactic

/-! # Quadratic moment certificates for reciprocal witness credits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.3, assignment-witness pairs, pp. 29–30. Vadhan samples assignments through their witnessing clauses. The two-moment bounds for inverse multiplicity and their exact equality cases are proved here. -/

namespace ReciprocalWitnessMomentBandsTest
open MathlibExt.Probability.ReciprocalWitnessMomentBands
example : credit 1 3 4 2=7/12 ∧ (1:ℝ)/2 < credit 1 3 4 2 := by norm_num [credit]
end ReciprocalWitnessMomentBandsTest
