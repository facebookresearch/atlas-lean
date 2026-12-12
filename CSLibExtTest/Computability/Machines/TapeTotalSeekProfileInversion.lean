/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.TapeTotalSeekProfileInversion
public meta import CSLibExt.Computability.Machines.TapeTotalSeekProfileInversion

open SeekTrace
private def needs (i : Nat) := if i=0 then 2 else if i=3 then 1 else 0
#guard bill 3 needs 0 == 3
#guard bill 3 needs 3 == 6
#guard initialMass 3 (bill 3 needs) 2 == 2
#guard initialMass 3 (bill 3 needs) 4 == 3
