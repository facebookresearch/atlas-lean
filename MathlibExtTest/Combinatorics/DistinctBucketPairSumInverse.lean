/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.DistinctBucketPairSumInverse
import Mathlib.Tactic

/-! # Distinct-bucket pair-sum observations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static hashing, p. 67. Vadhan stores keys in a hash directory. The aggregated pair-load experiment and recovery obstruction are derived here. -/

namespace DistinctBucketPairSumInverseTest
open MathlibExt.Combinatorics.DistinctBucketPairSumInverse
example : (deck (Polynomial.X+1)).eval 2=4 := by norm_num [deck,Polynomial.eval_comp]
end DistinctBucketPairSumInverseTest
