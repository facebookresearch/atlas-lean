/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SubgamePlanMultiplicity
import Mathlib.Tactic

open MathlibExt.GameTheory.SubgamePlanMultiplicity

example : (plans (fun _ : Unit => 0) (fun b : Bool => if b then 0 else 1)
    (fun x : ℝ => x)).card=3 := by
  classical
  have r := (sampling (fun _ : Unit => 0) (fun b : Bool => if b then 0 else 1)
    (fun x : ℝ => x)).1
  have setEq : (Finset.univ.filter (fun q : Unit × Bool => (0 : ℝ) = if q.2 then 0 else 1)) =
      {((), true)} := by ext ⟨_, b⟩; cases b <;> simp
  simpa only [setEq, Finset.card_singleton, Fintype.card_prod, Fintype.card_unit,
    Fintype.card_bool] using r
