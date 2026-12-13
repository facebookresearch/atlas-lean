/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.ClosedTapeLampParityBurstLengths
public meta import CSLibExt.Computability.Machines.ClosedTapeLampParityBurstLengths

open LampTour
#guard lamps false [2,2,1] == ([false,false,true],true)
#guard least [false,false,true] == 5
-- The last odd edge forces two positive even connectors; six steps cannot light these lamps.
example : ¬∃ x,linked x ∧ lamps false x=([false,false,true],true) ∧ 2*x.sum=6 := by
  intro e; obtain ⟨_,k,eq⟩ := (lengths [false,false,true] (by decide) true 6).1 e
  change 6=2*5+4*k at eq; omega
