/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.UnaryOpenDivisor
public meta import CSLibExt.Computability.Machines.UnaryOpenDivisor

open UnaryDivisor
private def u (n : Nat) := List.replicate n ()
#guard check (u 12) (u 3) (u 7) == (some 4,39)
#guard check (u 12) (u 4) (u 6) == (none,13)
#guard check (u 12) (u 7) (u 3) == (none,0)
#guard check (u 0) (u 0) (u 3) == (some 1,2)
