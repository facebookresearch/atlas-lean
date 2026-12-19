/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.OneBoundaryRunWindowEulerFibers
public meta import MathlibExt.Combinatorics.Words.OneBoundaryRunWindowEulerFibers

import Mathlib.Tactic
open RunBoundary
example : offsets false 1 0 (false,2) (true,0) = 1 := by decide
example : offsets true 1 0 (true,0) (false,2) = 0 := by decide
example : bits [(false,2),(true,0)] = [false,false,false,true] := by decide

private def loop := jumps (false,1) [(true,0),(false,1),(true,0),(false,1)]
example : survey loop false 1 0=2 ∧ survey loop true 1 0=0 := by decide
