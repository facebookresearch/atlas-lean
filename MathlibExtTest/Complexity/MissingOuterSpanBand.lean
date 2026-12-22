/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MissingOuterSpanBand
import Mathlib.Tactic

-- Both endpoint inventories contain twelve tickets at five ordered sites.
-- Count actual ordered pairs of draws. The second meter adds a background of
-- sixteen counts per 144 trials, independent of which pair of cuts is read.
example :
    let both := fun (p : List (ℕ × ℕ)) (i j : ℕ) =>
      (p.flatMap fun a => p.map fun b => if (a.1 ≤ i ∧ j < b.1) ∨
        (b.1 ≤ i ∧ j < a.1) then a.2*b.2 else 0).sum
    let f := both [(0,2),(1,2),(2,2),(3,2),(4,4)]
    let g := fun i j => 16+both [(0,1),(1,3),(2,4),(3,2),(4,2)] i j
    let short : List (ℕ × ℕ) := [(0,1),(0,2),(1,2),(1,3),(2,3)]
    short.map (fun p => f p.1 p.2)=short.map (fun p => g p.1 p.2) ∧
      f 0 3=16 ∧ g 0 3=20 ∧ f 0 2+f 1 3-f 1 2=8 ∧ min (f 0 2) (f 1 3)=24 := by decide
