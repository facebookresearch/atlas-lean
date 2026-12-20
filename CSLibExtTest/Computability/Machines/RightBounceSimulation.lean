/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.RightBounceSimulation
public meta import CSLibExt.Computability.Machines.RightBounceSimulation

open RightBounce Cslib.StepFunction
private def table (_ : Unit) (b : Bool) : Option (Unit × Bool × Dir) := some ((),!b,.stay)
private def input : (Unit × Bool) × Nat × (Nat → Bool) := (((),false),0,fun _ => false)
#guard (physical table input).map (fun z => (z.1.2,z.2.1,z.2.2 0)) == some (true,1,true)
#guard (runSteps (physical table) 2 input).map (fun z => (z.1.2,z.2.1,z.2.2 1)) ==
  some (false,0,false)
#guard (runSteps (physical table) 4 input).map (fun z => z.2.2 0) == some false
