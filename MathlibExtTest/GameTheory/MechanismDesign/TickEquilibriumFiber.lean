/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.TickEquilibriumFiber
import Mathlib.Tactic

open MathlibExt.GameTheory.TickEquilibriumFiber

example : Wins id (fun i : Bool => if i then 2 else 3) 3 := by
  intro i; cases i <;> decide
