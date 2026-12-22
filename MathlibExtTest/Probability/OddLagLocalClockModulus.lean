/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OddLagLocalClockModulus
import Mathlib.Tactic

/-! # A local inverse bound from odd-lag returns

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
*Foundations and Trends in Theoretical Computer Science* 7 (2012), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan bounds contraction along regular walks. The
quantitative speed separation using one local observation is local. -/

namespace OddLagLocalClockModulusTest
open MathlibExt.Probability.OddLagLocalClockModulus Matrix

example : reading (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1/2) 3 -
    reading (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (3/2) 3 = 1/4 := by
  norm_num [reading,pow_succ,Matrix.mul_apply,Fin.sum_univ_one,Matrix.one_apply]

end OddLagLocalClockModulusTest
