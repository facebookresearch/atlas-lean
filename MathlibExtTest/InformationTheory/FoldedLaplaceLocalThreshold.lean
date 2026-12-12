/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FoldedLaplaceLocalThreshold
import Mathlib.Tactic

open Real InformationTheory

-- At location log 2 the matched magnitude bit retains exactly 3/5 information.
-- A threshold one unit higher loses information strictly.
example : let t := log 2
    let P := fun c : ℝ => if c≤t then exp (-t)*sinh c else 1-exp (-c)*cosh t
    let u := sinh t/cosh t
    let D := fun c : ℝ => if c≤t then -P c else -(1-P c)*u
    let J := fun c : ℝ => (D c)^2/(P c*(1-P c))
    J t=3/5 ∧ J (t+1)<3/5 := by
  intro t P u D J; have tp : 0<t := log_pos (by norm_num)
  have h := folded_laplace_local_threshold t tp
  have eq : u=3/5 := by
    dsimp only [u,t]; rw [sinh_eq,cosh_eq,exp_neg,exp_log (by norm_num)]; norm_num
  have c := h.2.2.2 (t+1) (by positivity)
  exact ⟨h.2.2.1.trans eq,lt_of_le_of_ne (c.1.trans eq.le) (fun z => by
    have bad := c.2.mp (z.trans eq.symm); linarith only [bad])⟩
