/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.PersistentTransitionTableTranscriptOverlap
public meta import CSLibExt.Computability.Automata.PersistentTransitionTableTranscriptOverlap

import Mathlib.Tactic
open FrozenRuns

example : ¬∃ f : Bool → Bool, fits f [(false,false),(true,true),(false,true)] := by
  unfold fits; decide

example (w : (Bool → Bool) → ℚ) :
    fresh (fun _ _ : Bool => (1/2 : ℚ)) [(false,false),(true,true),(false,true)] = 1/8 ∧
    held w [(false,false),(true,true),(false,true)] = 0 := by
  constructor
  · norm_num [fresh]
  · classical
    unfold held; apply Finset.sum_eq_zero; intro b _; apply ite_eq_right
    intro h; have u := h (false,false) (by simp); have v := h (false,true) (by simp)
    exact Bool.false_ne_true (u.symm.trans v)
