/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SignedRegressionRefinement
import Mathlib.Tactic.NormNum

open InformationTheory Finset

-- No feature is retained. A noisy response equals the hidden sign with probability
-- 3/4. The sign correction lowers squared risk by exactly one quarter at its optimum.
example : let K := fun x y : Bool => if x = y then (3/4:ℝ) else 1/4
    let lab := fun b : Bool => if b then (1:ℝ) else -1
    let risk := fun f : Bool → ℝ => ∑ x, (1/2:ℝ) * ∑ y, K x y * (lab y - f x)^2
    IsGreatest (Set.range fun t : ℝ => risk (fun _ => 0) - risk (fun x => t * lab x)) (1/4) := by
  intro K lab risk
  have h := signed_regression_refinement (fun _ : Bool => (1/2:ℝ)) (by intro; norm_num)
    (by norm_num) K (by intro x; cases x <;> norm_num [K,Fintype.sum_bool]) lab
    (fun _ => ()) (fun _ => 0)
  let step := fun (t : ℝ) (x : Bool) => (0:ℝ) +
    if decide (0 ≤ ∑ y, K x y * lab y) then t else -t
  let err := ∑ x : Bool, (1/2:ℝ) * |(∑ y, K x y * lab y) - 0|
  have e : IsGreatest (Set.range fun t => risk (fun _ => 0) - risk (step t)) (err^2) := h.2.1
  have step_eq : step = fun t x => t * lab x := by
    funext t x; cases x <;> norm_num [step,K,lab,Fintype.sum_bool]
  have val : err ^ 2 = 1/4 := by norm_num [err,K,lab,Fintype.sum_bool]
  rw [val,step_eq] at e
  exact e
