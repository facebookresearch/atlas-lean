/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OneMissingCoinRootPolynomial
import Mathlib.Tactic

/-! # Anonymous one-trial omissions and rate-polynomial recovery

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, independent trials, pp. 22–23; §3.5.4, sample means and moments, pp. 68–69. Vadhan studies independent repetitions and finite sample averages. The anonymous deletion response and its missing coefficient are proved here. -/

open MathlibExt.Probability.OneMissingCoinRootPolynomial
namespace OneMissingCoinRootPolynomialTest
example : missed [1/2,1/2]=(2:Polynomial ℝ)*Polynomial.X-1 := by
  apply Polynomial.funext; intro a; norm_num [missed,Polynomial.eval_mul]; ring
end OneMissingCoinRootPolynomialTest
