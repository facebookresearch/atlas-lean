/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.InspectedDepthOddMassBand
import Mathlib.Tactic

-- Inspect every occupied slot of eight intervals, rather than comparing
-- only their depth drops. The all-even and half-odd rosters agree.
example :
    let depth := fun (L : List ℕ) => L.flatMap fun n => (List.range n).map fun j => min j (n-1-j)
    let a := [2,2,2,4,4,6,6,6]; let b := [2,2,3,3,5,5,6,6]
    (List.range 4).map (fun j => (depth a).count j)=(List.range 4).map (fun j => (depth b).count j) ∧ (a.filter (fun n => n%2==1)).length=0 ∧
      (b.filter (fun n => n%2==1)).length=4 := by decide
