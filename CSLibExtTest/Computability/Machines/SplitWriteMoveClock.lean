/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.SplitWriteMoveClock
public meta import CSLibExt.Computability.Machines.SplitWriteMoveClock

open SplitMotion
private def prog (q b : Bool) := if q then none else some (true,!b,false)
private def init : (Bool ⊕ (Bool × Bool)) × Nat × (Nat → Bool) := (.inl false,0,fun _ => false)
#guard (tick prog init).2.2 0
#guard !(halted prog (tick prog init))
#guard halted prog (tick prog (tick prog init))
