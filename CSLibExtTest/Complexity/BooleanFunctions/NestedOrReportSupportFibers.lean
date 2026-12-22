/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.NestedOrReportSupportFibers
public meta import CSLibExt.Complexity.BooleanFunctions.NestedOrReportSupportFibers

open NestedPools
#guard blocks ({0,1,2} : Finset Nat) {{0,1},{0,1,2},{2}} == {{0,1},{2}}
#guard blocks ({1} : Finset Nat) {{0},{1}} == {∅}
private def U : Finset Nat := {0,1,2,3}
private def positives : Finset (Finset Nat) := {{0,1},{0,1,2},{2}}
#guard (U.powerset.filter (fun s => ∀ p ∈ positives,(p ∩ s).Nonempty)).card == 6
#guard ∀ s ∈ U.powerset.filter (fun s => ∀ p ∈ positives,(p ∩ s).Nonempty),2 ∈ s
