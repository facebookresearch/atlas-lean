/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.IteratedBootstrapMeanDrift
import Mathlib.Tactic

/-! # Mean drift under repeated empirical resampling

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Lemma 3.27, p. 68. Vadhan samples repeatedly from a fixed oracle population. Here the empirical population replaces its parent after each generation; the finite-generation drift is local. -/

open MathlibExt.Probability.IteratedBootstrapMeanDrift Finset
namespace IteratedBootstrapMeanDriftTest
-- With values zero and two, the starting mean and within-population variance are one.
-- After two generations the mean square is 7/4, leaving only 1/4 of the original variance.
private def x (i : Fin 2) : ℝ := if i=0 then 0 else 2
example : generations 2 (fun v : Fin 2 → ℝ ↦ (avg v)^2) x=7/4 := by
  rw [(drift x 2).2.2]; norm_num [avg,x,Fin.sum_univ_two]
end IteratedBootstrapMeanDriftTest
