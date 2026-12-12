/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.MonochromePeelDecisionList
public meta import MathlibExt.Complexity.MonochromePeelDecisionList

open PeelList
private def q (i x : Bool) := i==x
#guard eval q false [(true,true),(false,false)] true
example : Fits q id Finset.univ := ⟨[(true,true)],false,by intro x _; cases x <;> rfl⟩
private def stuck (_ : Unit) (_ : Bool) := true
example : ¬Fits stuck id Finset.univ := by
  intro f; apply (criterion stuck id Finset.univ).1.mp f
  refine ⟨Finset.univ,fun _ h => h,?_⟩; unfold Core
  constructor
  · rintro ⟨b,h⟩; have u := h true (by simp); have v := h false (by simp); cases b <;> simp_all
  · intro _ b _ h; have u := h true (by simp) rfl; have v := h false (by simp) rfl
    cases b <;> simp_all
