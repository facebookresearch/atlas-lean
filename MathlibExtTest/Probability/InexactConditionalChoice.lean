/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.InexactConditionalChoice
import Mathlib.Tactic

/-! # Conditional expectations with uncertain scores

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.4.1–3.4.2, Algorithms 3.16–3.17, pp. 59–61. Vadhan compares exact conditional expectations and illustrates this by MaxCut. The adaptive error accounting and matching local examples here are derived independently. -/

open MathlibExt.Probability.InexactConditionalChoice Finset
namespace InexactConditionalChoiceTest

-- A tied report chooses the more likely child with mass 3/4. Symmetric uncertainty of
-- radius 1 then costs only 1/2 in its conditional mean, not the crude tolerance 2.
private noncomputable def p (b : Bool) : ℝ := if b then 1/4 else 3/4
example : penalty p (fun _ ↦ -1) (fun _ ↦ 1) false = 1/2 := by
  have h : (univ : Finset Bool).erase false = {true} := by decide +kernel
  norm_num [penalty,h,p]
-- When the only reporting error is the same exact offset at every child, there is no loss.
example (q : Bool → ℝ) (a : ℝ) (c : Bool) : penalty q (fun _ ↦ a) (fun _ ↦ a) c = 0 := by
  simp [penalty]
end InexactConditionalChoiceTest
