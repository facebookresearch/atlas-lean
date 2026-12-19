/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ErasedCheckpointOuterResidues
import Mathlib.Tactic

-- Replay actual integer ticks to the last surviving save. Of the nine equally
-- likely erasure-ticket pairs, four retain both saves and one retains neither.
private def walk (n x z : ℕ) (first second : Bool) := ((List.range n).map fun i =>
  let f := if first && decide (x ≤ i) then x else 0
  i-(if second && decide (n-z ≤ i) then n-z else f)).sum
private def bill (n x z : ℕ) := 4*walk n x z true true+2*walk n x z true false+
  2*walk n x z false true+walk n x z false false

example : bill 9 3 3=bill 9 3 4 ∧ bill 9 3 3<bill 9 4 4 ∧
    bill 12 4 5<bill 12 4 4 ∧ bill 12 4 5<bill 12 5 5 ∧
    bill 15 5 5>bill 15 5 6 ∧ bill 15 5 6=bill 15 6 6 := by decide
