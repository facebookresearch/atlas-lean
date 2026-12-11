/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.CFNMolecularClockPolytope

/-!
# Small CFN molecular clock trees
-/

@[expose] public section

namespace CFNMolecularClockTest

open CFNMolecularClock BinaryTree

private abbrev cherry : BinaryTree Unit := node () nil nil
private abbrev fork : BinaryTree Unit := node () cherry cherry

example : Realizes cherry (fun _ => true) false :=
  ⟨true, true, rfl, rfl, trivial, trivial⟩

example : ¬ Realizes cherry (fun _ => true) true := by
  rintro ⟨a, b, h, h', -⟩
  cases a <;> cases b <;> contradiction

-- On the balanced quartet, the two cherry paths coexist but cannot send a strand to the root.
example : Realizes fork (fun i => i.isSome) false :=
  ⟨false, false, rfl, rfl, ⟨true, true, rfl, rfl, trivial, trivial⟩,
    ⟨true, true, rfl, rfl, trivial, trivial⟩⟩

example : ((polytope cherry).extremePoints ℝ).ncard = 2 :=
  ncard_extremePoints_polytope cherry

example : ((polytope (.node () cherry .nil)).extremePoints ℝ).ncard = 3 :=
  ncard_extremePoints_polytope _

example : ((polytope fork).extremePoints ℝ).ncard = 5 := ncard_extremePoints_polytope _

end CFNMolecularClockTest
