/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CategoricalPairFairAbstention
import Mathlib.Tactic

/-! # Exact conditional bits from two categorical draws

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, iid biased sources and Definition 6.1, pp. 167–168. Vadhan discusses deterministic extraction from biased coin sources. Here the alphabet can be any finite set and the classification concerns a two-draw rule with an explicit abstention outcome. -/

open MathlibExt.Probability.CategoricalPairFairAbstention Finset
namespace CategoricalPairFairAbstentionTest
-- Orient 01 and 10 in opposite directions, rejecting the ties. At bias one quarter
-- the two orientations have mass 3/16 each, so the output imbalance is zero.
private noncomputable def p (i : Bool) : ℝ := if i then 1/4 else 3/4
private def s (i j : Bool) : ℝ := if i=j then 0 else if i then 1 else -1
example : imbalance p s=0 ∧ imbalance p (fun i j ↦ |s i j|)=3/8 := by
  norm_num [imbalance,p,s,Fintype.sum_bool]
end CategoricalPairFairAbstentionTest
