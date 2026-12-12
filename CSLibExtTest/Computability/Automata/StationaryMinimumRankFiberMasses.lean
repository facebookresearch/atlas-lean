/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.StationaryMinimumRankFiberMasses
public meta import CSLibExt.Computability.Automata.StationaryMinimumRankFiberMasses

open RankMass
private def reset (x : Bool) (a : Bool) := if a then true else x
example : Sync reset ({false,true} : Finset Bool) := ⟨[true],true,by simp [reset]⟩
