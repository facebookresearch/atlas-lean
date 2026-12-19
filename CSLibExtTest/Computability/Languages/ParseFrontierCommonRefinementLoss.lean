/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.ParseFrontierCommonRefinementLoss
public meta import CSLibExt.Computability.Languages.ParseFrontierCommonRefinementLoss

import Mathlib.Tactic
open FrontierLoss
private def ct : Bool → Bool → ℕ := fun h x => if x then 4 else if h then 3 else 1
example : ¬fit 4 3 (fun a b : Bool => a=false ∧ b=true) ct (fun h k _ => h=true ∧ k=false) := by
  intro H
  have w := (obstruction 4 3 (by decide) _ ct (by
    intro h x y e; obtain ⟨rfl,rfl⟩:=e; cases h <;> decide) _).mp H
  have step : Step (fun a b : Bool => a=false ∧ b=true) ct (fun h k _ => h=true ∧ k=false)
      (false,false) (true,false) 0 := .compare true false false ⟨rfl,rfl⟩
  have z:=w _ _ 0 (Route.add (Route.stay _) step); norm_num [ct] at z
