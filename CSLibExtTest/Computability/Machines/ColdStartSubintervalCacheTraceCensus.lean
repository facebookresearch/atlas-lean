/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.ColdStartSubintervalCacheTraceCensus
public meta import CSLibExt.Computability.Machines.ColdStartSubintervalCacheTraceCensus

import Mathlib.Tactic
open CacheAtlas
private def requests (j : Nat) := [0,1,0,2,0,1][j]?.getD 0
example : cache 2 requests 0 5=[4,3] := by decide
example : hits 2 requests 0 6=2 ∧ hits 2 requests 1 6=1 := by decide
example : hits 0 requests 0 6=0 := by decide
example : ways 3 2 0 [] [none,none,some 0,none,some 2,none]=6 := by decide
example : ways 3 1 0 [] [none,none,some 0]=0 := by decide
