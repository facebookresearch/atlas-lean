/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OneTailLaplaceMeanFit
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- These laws agree on the whole upper tail and hence on the conditional excess law.
-- Their unconditional means split them; the mode alone does not follow from the tail.
open Real in
example :
    let tail := fun (a t x : ℝ) => exp (t-x)/(a+1)
    let t := log (1/4); let T := log (1/2)
    (∀ x : ℝ,tail 1 t x=tail 3 T x) ∧ t+1-1≠T+1-3 := by
  intro tail t T; refine ⟨fun x => ?_,?_⟩
  · dsimp only [tail,t,T]; rw [exp_sub,exp_sub,exp_log (by norm_num),exp_log (by norm_num)]; ring
  · have l := log_lt_sub_one_of_pos (by norm_num : 0<(2:ℝ)) (by norm_num)
    have e : T-t=log 2 := by dsimp only [t,T]; rw [←log_div (by norm_num) (by norm_num)]; norm_num
    linarith only [l,e]
