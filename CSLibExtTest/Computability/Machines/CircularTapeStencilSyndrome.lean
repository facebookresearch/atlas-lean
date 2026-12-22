/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.CircularTapeStencilSyndrome
public meta import CSLibExt.Computability.Machines.CircularTapeStencilSyndrome

import Mathlib.Tactic.Ring

open Polynomial RingStencil
example (s : Rat[X]) : written 3 0 s=0 := by simp [written]
example (s : Rat[X]) : written 4 1 s=s%(X^4-1) := by simp [written]
example (s : Rat[X]) : written 3 (X+1) ((X^3)*s)=written 3 (X+1) s := by
  apply Polynomial.mod_eq_of_dvd_sub; use (X+1)*s; ring
