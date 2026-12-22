/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BalancedFoldMeanScore
import Mathlib.Tactic

open Finset InformationTheory

-- Leave-one-out with the two centered observations -1 and 1 gives score four.
example : let x : Fin 2 → ℝ := ![-1,1]
    let A := fun j : Fin 2 => ∑ i : Fin 2,if i=j then x i else 0
    (∑ i : Fin 2,(x i+A i)^2)/2=4 := by
  intro x A
  have h := balanced_fold_mean_score (Ω:=Unit) 0 0 x (by norm_num [x,Fin.sum_univ_two])
    (fun _ => 1) (by simp) (fun _ i => i) (by intros; simp)
    (by intro i j ne; simp [ne])
  have q := h.2
  norm_num [A,x,Fin.sum_univ_two] at q ⊢
