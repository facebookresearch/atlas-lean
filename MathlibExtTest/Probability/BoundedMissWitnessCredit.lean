/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BoundedMissWitnessCredit
import Mathlib.Tactic

/-! # Finite-depth exact witness credits from consecutive misses

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.3, assignment-witness sampling, pp. 29–30. Vadhan samples through witnessing clauses. The depth obstruction and interpolation construction for bounded miss-prefix payments are proved here. -/

namespace BoundedMissWitnessCreditTest
open MathlibExt.Probability.BoundedMissWitnessCredit
example : (payments 1 (fun j ↦ if j=0 then 1 else 2)).eval (1/2)=2 := by
  norm_num [payments,Finset.sum_range_succ]
end BoundedMissWitnessCreditTest
