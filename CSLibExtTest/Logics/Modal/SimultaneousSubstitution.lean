/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.SimultaneousSubstitution

open Cslib.Modal

private def oneEdge : KripkeModel Bool Unit :=
  ⟨⟨false⟩, fun w v => w = false ∧ v = true, fun w _ => w = true⟩

private def replace : Bool → Formula Unit
  | false => .box (.atom ())
  | true => .atom ()

private def prem : Formula Bool := .imp (.atom false) (.box (.atom true))

-- The atom type changes twice; original atoms select different replacement formulas.
example : (prem.substituteAtoms replace).substituteAtoms (fun _ => .bot) =
    Formula.imp (.box .bot) (.box .bot : Formula Empty) :=
  prem.substituteAtoms_comp replace (fun _ => .bot)

-- The induced valuation can inspect successors, so it is not just atom renaming.
example : (oneEdge.valuationOfSubstitution replace).Satisfies false (.atom false) :=
  (oneEdge.satisfies_substituteAtoms replace (.atom false) false).mp (fun _ h => h.2)

example : ¬ (oneEdge.valuationOfSubstitution replace).Satisfies false (.atom true) := by
  intro h
  exact Bool.noConfusion ((oneEdge.satisfies_substituteAtoms replace (.atom true) false).mpr h)

private def reflexiveFrame : KripkeModel Unit Unit := ⟨⟨()⟩, Eq, fun _ _ => False⟩

-- The reflexive-frame instance of box elimination remains valid after inserting a box.
example : reflexiveFrame.Valid (.imp (.box (.box .bot)) (.box .bot)) :=
  reflexiveFrame.valid_substituteAtoms_of_forall (fun _ => .box .bot)
    (.imp (.box (.atom ())) (.atom ())) (fun _ w h => h w rfl)
