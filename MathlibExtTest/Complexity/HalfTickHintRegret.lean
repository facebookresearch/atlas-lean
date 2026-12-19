/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HalfTickHintRegret
import Mathlib.Tactic

-- Price units are half ticks. Compute the value with perfect foresight and
-- the better single action after each hint, with no triangle formula.
private def loss (rows : List (ℕ × ℕ)) (x : ℕ) := (rows.map fun (a,b) =>
  max (2*a) x+max (2*b) x-max (2*a+2*b) (2*x)).sum

example :
    let a := [(0,5),(1,4),(2,3)]
    let b := [(0,6),(1,4),(2,3)]
    [loss a 4,loss a 5,loss a 6]=[6,9,6] ∧
      2*loss b 5=loss b 4+loss b 6+4 := by decide

example :
    let a := [(0,7),(1,6),(2,5),(3,4)]
    let b := [(0,6),(1,7),(2,4),(3,5)]
    (List.range 9).all (fun j => decide (loss a (2*j)=loss b (2*j))) ∧
      loss a 7=loss b 7+4 := by decide
