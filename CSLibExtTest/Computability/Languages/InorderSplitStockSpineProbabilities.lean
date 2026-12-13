/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.InorderSplitStockSpineProbabilities
public meta import CSLibExt.Computability.Languages.InorderSplitStockSpineProbabilities

import Mathlib.Tactic
open SpineStock
example : runs (fun n (_ : Unit) => if n=2 then [1,1] else [])
    [2] [(2,()),(1,()),(1,())] := by simp [runs]
example : queue 2 [(4,0),(2,3),(1,0),(2,1)] = [3,1] := by decide
example : ¬runs (fun n (_ : Unit) => if n=2 then [1,1] else [])
    [2] [(2,()),(1,())] := by simp [runs]
