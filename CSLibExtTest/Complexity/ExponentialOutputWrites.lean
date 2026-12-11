/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.ExponentialOutputWrites
public meta import CSLibExt.Complexity.ExponentialOutputWrites

open OutputWrites MetaMathlibExt
#guard output [none,some true,none,some false] == [true,false]
#guard (Computability.encodeNat (2^(2^3))).length == 9
#guard (Computability.encodeNat (2^3)).length == 4
example (x : Nat) : x+1 ≤ ((Computability.encodeNat (2^x)).map some).length := by
  apply write_floor; simp [output]
