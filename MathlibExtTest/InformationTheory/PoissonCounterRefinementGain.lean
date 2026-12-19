/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PoissonCounterRefinementGain
import Mathlib.Tactic

open Real Finset InformationTheory

-- At unit rate the derivative of the at-least-two probability is exp(-1).
-- Distinguishing two rather than one exact values increases Fisher information.
example : let w := fun (r : ℝ) (n : ℕ) => exp (-r)*r^n/n.factorial
    let S := fun r k => 1-∑ i ∈ range k,w r i
    let h := fun k : ℕ => if k=0 then 0 else w 1 (k-1)
    let J := fun k => (∑ i ∈ range k,w 1 i*((i:ℝ)/1-1)^2)+(h k)^2/S 1 k
    HasDerivAt (fun r => S r 2) (exp (-1)) 1 ∧ J 1<J 2 := by
  intro w S h J
  have cert := poisson_counter_refinement_gain 1 (by norm_num)
  refine ⟨?_,cert.2.2.1 (by decide : 1<2)⟩
  convert (cert.1 2).1 using 1; norm_num [w]
