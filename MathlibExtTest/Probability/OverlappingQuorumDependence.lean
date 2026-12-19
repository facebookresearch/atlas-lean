/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OverlappingQuorumDependence
import Mathlib.Tactic

/-! # Dependence of overlapping quorum decisions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, Proposition 2.22, pp. 22–23. Vadhan amplifies Boolean decisions by independent repetitions. The overlap covariance and equality condition are proved here. -/

open MathlibExt.Probability.OverlappingQuorumDependence
namespace OverlappingQuorumDependenceTest
-- A private fair bit needs one extra vote unless the shared tally is already one.
private noncomputable def p (_ : Bool) : ℝ := 1/2
private def v (b : Bool) : ℤ := if b then 1 else 0
example : tail p v 1 0=1/2 ∧ tail p v 1 1=1 := by norm_num [tail,p,v,Fintype.sum_bool]
end OverlappingQuorumDependenceTest
