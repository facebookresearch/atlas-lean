/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CommonPhaseStratumSampling
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Shared phases and cyclic offsets for stratified samples

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, variance expansion, pp. 68–69. Vadhan computes sampling variance under pairwise independence. Here the only randomness once offsets have been fixed is one shared phase, and the averaging argument selects the offsets. -/

open MathlibExt.Probability.CommonPhaseStratumSampling Finset
namespace CommonPhaseStratumSamplingTest
-- Opposite offsets in two identical binary strata cancel the score at every shared
-- phase. Equal offsets align the rows, producing squared totals four at both phases.
private def f (_ : Bool) (t : ZMod 2) : ℝ := if t=0 then 1 else -1
example : risk f (fun i : Bool ↦ if i then 1 else 0)=0 ∧ risk f (fun _ ↦ 0)=8 := by
  have e : (univ : Finset (ZMod 2))={0,1} := by decide +kernel
  have two : (2 : ZMod 2)=0 := by decide +kernel
  norm_num [risk,f,e,Fintype.sum_bool]
  rw [ite_eq_left two]; norm_num
end CommonPhaseStratumSamplingTest
