/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LateAgreementUnknownCatalogue
import Mathlib.Tactic

-- A tick has 42 tickets: a hold ticket or a redraw ticket carrying one
-- specific label. Start with the stationary ticket weights, and propagate
-- the mass away from the original label through later ticks. The strict
-- survey discards every track that reached the initial label again.
private def away (bag : List ℕ) (strict : Bool) (h : ℕ) :=
  let hold := 42-bag.sum
  (bag.map fun z => Id.run do
    let mut off := 0; let mut same := 1
    for _ in List.range h do
      let enter := same*(bag.sum-z)+off*(42-z)
      same := if strict then 0 else same*(hold+z)+off*z
      off := enter
    return z*off).sum

example : let a := [1,6]; let b := List.replicate 9 1++[6,6]
          (List.range 6).all (fun h =>
            away a true (h+1)*away b true 1==away b true (h+1)*away a true 1)=true ∧
          away a false 4*b.sum ≠ away b false 4*a.sum := by decide
