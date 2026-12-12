/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.AdaptiveOracleInlining
public meta import CSLibExt.Computability.Complexity.AdaptiveOracleInlining

open OracleInlining
private def sub (k : Nat) : Tree Nat Bool := .ask k (.done true) (.ask (k+10) (.done false) (.done true))
private def outer : Tree Nat Bool := .ask 1 (.ask 2 (.done false) (.done true)) (.done true)
#guard run (fun k => k == 1) (inlineTree sub outer) == ([1,11,2],true)
#guard run (fun _ => false) (inlineTree sub outer) == ([1],true)
