/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.AdaptiveThreeReadBayes
import Mathlib.Tactic

open InformationTheory

-- At crossover 1/4, a read cost of 1/22 favors the adaptive third read;
-- at cost 1/8 a single observation is optimal.
example :
    let V := fun (c : ℝ) => Nat.rec (motive := fun _ => ℝ → ℝ → ℝ) (fun a b => min a b)
      (fun _ F a b => min (min a b) (c*(a+b)+F ((1-1/4)*a) ((1/4)*b)+F ((1/4)*a) ((1-1/4)*b)))
    V (1/22) 3 (1/2) (1/2)=93/352 ∧ V (1/8) 3 (1/2) (1/2)=3/8 := by
  intro V
  have a := (adaptive_three_read_bayes (1/4) (1/22) ⟨by norm_num,by norm_num⟩ (by norm_num)).1
  have b := (adaptive_three_read_bayes (1/4) (1/8) ⟨by norm_num,by norm_num⟩ (by norm_num)).1
  change V _ 3 (1/2) (1/2)=_ at a b; exact ⟨by rw [a]; norm_num,by rw [b]; norm_num⟩
