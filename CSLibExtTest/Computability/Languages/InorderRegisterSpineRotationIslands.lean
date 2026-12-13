/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.InorderRegisterSpineRotationIslands
public meta import CSLibExt.Computability.Languages.InorderRegisterSpineRotationIslands

import Mathlib.Tactic
open RegisterIslands Tree

example : reg (fork (fork leaf leaf) (fork leaf leaf)) = 2 := by decide

private def gap (n : ℕ) := if n = 2 then leaf else fork leaf leaf
example : reads 2 gap 0 [true,true,true] ∧ reads 2 gap 0 [false,false,false] := by
  have lo j : reg (gap j) ≤ 1 := by unfold gap; split_ifs <;> decide
  constructor <;> apply (terminal 1 gap lo 0 _).mpr <;> decide +kernel
