/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PosteriorCollisionRefinementGain
import Mathlib.Tactic

/-! # Collision gain from a finer shared label

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, Definition 6.7 and Lemma 6.8, pp. 171–172; §6.4, Problem 6.1(2), p. 203. Vadhan defines collision probability and asks a conditional min-entropy question. The two-copy experiment and exact posterior refinement gain here concern collision probability, not a logarithmic conditional entropy. -/

open MathlibExt.Probability.PosteriorCollisionRefinementGain Finset
  MathlibExt.Probability.FiniteConditioning
namespace PosteriorCollisionRefinementGainTest
-- A fair bit observed exactly has a point posterior. Forgetting the bit entirely gives
-- equal posterior masses instead, so the two-copy agreement rate drops from one to one half.
private noncomputable def w (_ : Bool) : ℝ := 1/2
private def p (y a : Bool) : ℝ := if y=a then 1 else 0
example (a : Bool) : cellMean w (fun _ ↦ ()) (fun y ↦ p y a) ()=1/2 := by
  cases a <;> norm_num [cellMean,cellMass,p,w,Fintype.sum_bool]
end PosteriorCollisionRefinementGainTest
