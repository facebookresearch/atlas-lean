/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UnlabelledWindowOccupancyInformation
import Mathlib.Tactic

open Real InformationTheory

-- With exposure lengths one and two at rate log 2 the exact singleton
-- label information is 1/24, beyond that in the number of occupied windows.
example : let r := log 2; let E := fun x t : ℝ => exp (-x*t)
    let P := fun t => (1-E 1 t)*E 2 t; let Q := fun t => E 1 t*(1-E 2 t)
    let F := fun f : ℝ → ℝ => (deriv f r)^2/f r
    F P+F Q-F (fun t => P t+Q t)=1/24 := by
  intro r E P Q F
  have eq := (unlabelled_window_occupancy_information 1 2 r (by norm_num) (by norm_num)
    (log_pos (by norm_num))).1
  have u : E 1 r=1/2 := by
    dsimp only [E,r]; rw [neg_one_mul,exp_neg,exp_log (by norm_num)]; norm_num
  have v : E 2 r=1/4 := by
    dsimp only [E,r]; rw [neg_mul,exp_neg,two_mul,exp_add,exp_log (by norm_num)]; norm_num
  let C := F (fun t => E 1 t*E 2 t)+F (fun t => (1-E 1 t)*(1-E 2 t))
  change C+F P+F Q-(C+F (fun t => P t+Q t))=P r*Q r/(P r+Q r)*(1/(1-E 1 r)-2/(1-E 2 r))^2 at eq
  dsimp only [P,Q] at eq ⊢; rw [u,v] at eq
  linarith only [eq]
