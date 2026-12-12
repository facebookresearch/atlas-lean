/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.TimedTapeHeadCoverNumber
public meta import CSLibExt.Computability.Machines.TimedTapeHeadCoverNumber

import Mathlib.Tactic

open HeadCover
example : Track (fun t => t+7) := by intro s t; simp
example : ¬Track (fun t => 2*t) := by intro h; have := h 1 0; contradiction
private def addr (i : Bool) : Int := if i then 4 else 0
example : ¬Serves (fun _ : Bool => (0:Int)) addr 1 := by
  rintro ⟨f,_,all'⟩; obtain ⟨i,l⟩ := all' false; obtain ⟨j,r⟩ := all' true
  have e : i=j := Subsingleton.elim ..; rw [e] at l; simp [addr] at l r; omega
example : Serves (fun _ : Bool => (0:Int)) addr 2 := by
  refine ⟨fun j _ => if j.val=0 then 0 else 4,fun _ s t => by simp,?_⟩
  intro i; cases i; exact ⟨0,rfl⟩; exact ⟨1,rfl⟩
