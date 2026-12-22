/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MeanOnlyOrderRegret
import Mathlib.Tactic

-- Sum actual tickets' surplus and shortage bills, then find the best
-- comparison order by trying all 25 capacities. Here 24 units represent
-- full capacity; every book has mean demand nine units.
private def bill (w : List ℕ) (x : ℕ) := (w.map fun demand => (x-demand)+(demand-x)).sum
private def extra (w : List ℕ) := bill w 8-((List.range 25).map (bill w)).foldl min (bill w 8)

example : let a := [0,0,0,0,0,24,24,24]; let b := [0,12,12,12]; let t := [3,3,3,3,3,24,24]
          a.sum=9*a.length ∧ b.sum=9*b.length ∧ t.sum=9*t.length ∧
          extra a=2*a.length ∧ extra b=2*b.length ∧ extra t>2*t.length := by decide
