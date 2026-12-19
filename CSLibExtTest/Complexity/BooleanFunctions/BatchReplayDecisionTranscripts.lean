/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.BatchReplayDecisionTranscripts
public meta import CSLibExt.Complexity.BooleanFunctions.BatchReplayDecisionTranscripts

open BatchReplay StatMech.OSSS
private def t : DecisionTree Bool := .node true (.node true (.leaf true)
  (.node false (.leaf false) (.leaf false))) (.leaf true)
#guard transcript t (fun _ => true) 3 == [(true,true),(true,true)]
#guard transcript t (fun _ => false) 3 == [(true,false)]
#guard transcript t (fun _ => true) 0 == []
example : Replays t 3 {true} := by
  intro x y eq; have e := eq true (by simp)
  cases b : x true <;> simp [transcript,t,←e,b]
example : ¬Replays t 1 ∅ := by
  intro h; have bad := h (fun _ => false) (fun _ => true) (by simp)
  simp [t,transcript] at bad
