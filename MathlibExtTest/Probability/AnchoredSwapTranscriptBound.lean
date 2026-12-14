/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AnchoredSwapTranscriptBound
import Mathlib.Tactic

/-! # Pooled anchor-return swaps control complete transcript errors

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan studies finite walk contraction. The repeated-return survey and pathwise-payoff stability bound for persistent transition mixtures are local. -/

namespace AnchoredSwapTranscriptBoundTest
open Finset MathlibExt.Probability.AnchoredSwapTranscriptBound

private noncomputable def table (p : ℝ) (i j : Bool) : ℝ :=
  if i then (if j then p else 1-p) else 1/2

private def win : List Bool → ℝ
  | [true] => 1
  | _ => 0

-- Two equally likely environments cancel their one-step forecast biases. They do not
-- cancel in the squared comparison or the repeated-return measurement.
example :
    let d := fun p : ℝ ↦
      reward (table p) 1 true win - reward (fun _ ↦ table p false) 1 true win
    let g := fun p : ℝ ↦ (1/2)*(1-p)*((1/2)*p-(1-p)*(1/2))
    d (1/4)+d (3/4) = 0 ∧ (d (1/4)^2+d (3/4)^2)/2 = 1/16 ∧
    (g (1/4)^2+g (3/4)^2)/2 = 5/1024 := by norm_num [reward,table,win,Fintype.sum_bool]

end AnchoredSwapTranscriptBoundTest
