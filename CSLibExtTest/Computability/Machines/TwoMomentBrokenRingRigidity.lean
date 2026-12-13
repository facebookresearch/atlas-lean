/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.TwoMomentBrokenRingRigidity
public meta import CSLibExt.Computability.Machines.TwoMomentBrokenRingRigidity

import Mathlib.Tactic
open BrokenRing Finset

private def l (i : Fin 4) : ℚ := if i=0 then 2 else 1
private def p (_ : Fin 4) : ℚ := 1/4
example : moment l p 1 {0} = 9/4 := by norm_num [moment,l,p,Fin.sum_univ_four]
example : moment l p 2 {0} = 21/4 := by norm_num [moment,l,p,Fin.sum_univ_four]
example : moment l p 1 ∅ = 0 := by simp [moment]
