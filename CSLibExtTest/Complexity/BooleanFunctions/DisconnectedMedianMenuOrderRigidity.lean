/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.DisconnectedMedianMenuOrderRigidity
public meta import CSLibExt.Complexity.BooleanFunctions.DisconnectedMedianMenuOrderRigidity

import Mathlib.Tactic
open MedianRigidity

example : read (fun i : Fin 3 => (i.val : ℤ)) 0 2 1 = 2 := by decide

-- Opposite rankings disagree on a pair; a ranking agrees with itself.
example : sign (fun i : Fin 2 => (i.val : ℤ)) (fun i => -(i.val : ℤ)) 0 1 = false := by decide
example : sign (fun i : Fin 2 => (i.val : ℤ)) (fun i => (i.val : ℤ)) 0 1 = true := by decide

private def allTriples := (Finset.univ : Finset (Fin 8 × Fin 8 × Fin 8)).filter fun t =>
  let (i,j,k) := t
  i < j ∧ j < k ∧ board i j = board j k ∧ board i j = board i k

example : allTriples.card = 16 := by decide +kernel
