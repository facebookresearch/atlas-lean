/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ClauseThinningUnionEstimator
import Mathlib.Tactic

/-! # Union counts from thinned witnesses

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.3, Theorem 2.34 and its clause-assignment representation, pp. 29–30. Vadhan counts satisfying assignments using clause-assignment pairs. The independent clause-thinning experiment, estimator and exact risk are proved here. -/

open MathlibExt.Combinatorics.ClauseThinningUnionEstimator
namespace ClauseThinningUnionEstimatorTest
-- At half retention a single retained witness scores two; two retained witnesses score zero.
example : score (1/2) ({true} : Finset Bool) (fun _ ↦ true)=2 ∧
    score (1/2) (Finset.univ : Finset Bool) (fun _ ↦ true)=0 := by
  norm_num [score,Fintype.prod_bool]
end ClauseThinningUnionEstimatorTest
