/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SurvivalFollowupInformation
import Mathlib.Tactic

open Real InformationTheory

-- At first time log two, the gain from a further gap log four is
-- two thirds of the squared first time, not the unconditional gap information.
example : let t := log 2; let s := 2*t; let p := exp (-t); let q := exp (-s)
    (t*p)^2/(1-p)+(p*(-t*(1-q)+s*q))^2/(p*(1-q))+(p*q*(t+s))^2/(p*q)=5*t^2/3 := by
  intro t s p q
  have tp : 0<t := log_pos (by norm_num)
  have eq := survival_followup_information.1 t tp s (by dsimp [s]; positivity)
  have e : exp t=2 := exp_log (by norm_num)
  have f : exp s=4 := by dsimp only [s]; rw [two_mul,exp_add,e]; norm_num
  apply eq.trans
  change t^2/(exp t-1)+exp (-t)*(s^2/(exp s-1))=5*t^2/3
  rw [e,f,exp_neg,e]; dsimp only [s]; ring
