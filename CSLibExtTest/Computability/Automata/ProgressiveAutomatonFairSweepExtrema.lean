/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.ProgressiveAutomatonFairSweepExtrema
public meta import CSLibExt.Computability.Automata.ProgressiveAutomatonFairSweepExtrema

open SweepChain
private def move (x : Fin 3) (a : Bool) : Fin 3 :=
  if x=0 ∧ a=false then 1 else if x=1 ∧ a=true then 2 else x
#guard [true,false].foldl move 0 == 1
#guard [false,true].foldl move 0 == 2
