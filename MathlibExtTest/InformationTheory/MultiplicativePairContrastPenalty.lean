/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MultiplicativePairContrastPenalty
import Mathlib.Tactic

open InformationTheory Finset

-- Two contrast factors, one and two, do not permit a normalized arithmetic
-- midpoint to match the geometric rule's squared risk.
example : let d : Bool → ℝ := fun j => if j then 2 else 1
    let E := fun f : ℝ → ℝ → ℝ => ∑ _ : Unit,∑ j,(1:ℝ)*(1/2)*f (1*d j) (1/d j)
    let m := ∑ _ : Unit,(1:ℝ)*1
    let n := ∑ j,(1/2:ℝ)*(d j+1/d j)
    E (fun x y => (Real.sqrt (x*y)/m-1)^2) ≠ E (fun x y => ((x+y)/(m*n)-1)^2) := by
  intro d E m n eq
  have h := multiplicative_pair_contrast_penalty (fun _ : Unit => (1:ℝ)) (fun _ => 1)
    (fun _ : Bool => (1/2:ℝ)) d (by simp) (by intro; norm_num) (by simp)
    (by intro j; cases j <;> norm_num [d]) (by simp) (by norm_num [Fintype.sum_bool])
  have z := h.2.2.2.2.mp eq
  have e := (z false).trans (z true).symm; norm_num [d] at e
