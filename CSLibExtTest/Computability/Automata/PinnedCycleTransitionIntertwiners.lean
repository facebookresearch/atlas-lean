/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.PinnedCycleTransitionIntertwiners
public meta import CSLibExt.Computability.Automata.PinnedCycleTransitionIntertwiners

open CycleLift
#guard next (2 : Fin 3) == 0
#guard next (0 : Fin 3) == 1
example : ¬Fits (fun _ : Unit => 1) Bool.not (fun _ _ => Finset.univ) (fun _ _ => true) := by
  intro h; have e := (h () 0).2; contradiction
