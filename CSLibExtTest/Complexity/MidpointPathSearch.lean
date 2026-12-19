/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.MidpointPathSearch
import Mathlib.Tactic

/-! # Recomputing a path through a diamond, including padding and rejection -/

namespace Cslib.Complexity.MidpointPathSearchTest
open MidpointPathSearch

private def edge (a b : Fin 4) : Bool :=
  (a == 0 && (b == 1 || b == 2)) || ((a == 1 || a == 2) && b == 3)
private abbrev R (a b : Fin 4) := edge a b = true
private def order : List (Fin 4) := [0,2,1,3]

-- The first successful midpoint in this order is 2. A different enumeration selects 1.
example : lookup R order 1 0 3 1 = (some 2,2) ∧
    lookup R [0,1,2,3] 1 0 3 1 = (some 1,2) := by decide

-- At depth two the very first midpoint is the start itself. The reconstructed walk
-- therefore has two stutters at 0 even though there is no loop edge at 0.
example : (List.range 5).map (fun i ↦ (lookup R order 2 0 3 i).1) =
    [some 0,some 0,some 0,some 2,some 3] ∧ (lookup R order 2 0 3 3).2 = 3 := by decide

-- A sink need not retain the witness: sum the emitted vertex indices in a single accumulator.
example : emit R order 2 0 3 (fun a v ↦ a + v.val) 0 = (some 5,3) ∧
    emit R order 2 3 0 (fun a v ↦ a + v.val) 0 = (none,3) := by decide

-- Direction matters, and output is rejected at every index of the reverse request.
example : ∀ i : Fin 5, lookup R order 2 3 0 i.val = (none,3) := by decide

-- On a directed four-vertex chain, two steps do not suffice, but the N−1 cutoff does.
private abbrev next (a b : Fin 4) := b.val = a.val + 1
example : (lookup next order 1 0 3 0).1 = none ∧
    (lookup next order (Nat.clog 2 (4-1)) 0 3 4).1 = some 3 := by decide

-- Reaching oneself requires no edge; a graph with one vertex is decided at depth zero with one
-- frame.
example : lookup (fun _ _ : Unit ↦ False) [()] (Nat.clog 2 (1-1)) () () 0 = (some (),1) := by
  decide
end Cslib.Complexity.MidpointPathSearchTest
