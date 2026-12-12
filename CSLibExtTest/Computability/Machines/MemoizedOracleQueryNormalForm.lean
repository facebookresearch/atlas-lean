/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.MemoizedOracleQueryNormalForm
public meta import CSLibExt.Computability.Machines.MemoizedOracleQueryNormalForm

open OracleCache
private def t : Tree Nat Bool := .ask 1 (.done false) (.ask 1 (.done false) (.done true))
#guard run (fun _ => true) (specialize t (fun _ => none)) == ([1],true)
#guard run (fun _ => true) (specialize t (fun _ => some true)) == ([],true)
