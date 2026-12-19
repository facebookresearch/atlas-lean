/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.ParseRuleCensusReservedPrefix
public meta import CSLibExt.Computability.Languages.ParseRuleCensusReservedPrefix

open RuleCensus
private def h (r : Bool) : Nat := if r then 1 else 0
private def c (r : Bool) : List Nat := if r then [0,0] else []
example : run h c [1] [true,false,false] [] := by
  exact run.use (r:=true) (t:=[])
    (run.use (r:=false) (t:=[0]) (run.use (r:=false) (t:=[]) (.idle [])))
-- Two copies consume exactly four leaf tokens regardless of which one appears first in the census.
example : ((List.replicate 2 [true,false,false]).flatten.count false)=4 := by decide
