/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BlindRankPanelMirrorClasses
import Mathlib.Tactic

-- A ten-ticket opponent has an asymmetric interior but matching end cells.
-- Count the opponent tickets on either side of each challenger. Shifting mass
-- between equally wide *nonmirror* interior cells fools one rival but not two.
example :
    let tickets : List ℕ := [0,1,1,2,3,3,4,4,4,5]
    let f := fun (i n : ℕ) => (tickets.filter (fun k => k < i)).length^n+(tickets.filter (fun k => i < k)).length^n
    (∀ n,f 0 n=f 5 n) ∧ f 1 1=f 3 1 ∧ f 1 2≠f 3 2 := by
  intro tickets f; refine ⟨fun n => ?_,by decide,by decide⟩
  change (0:ℕ)^n+9^n=9^n+0^n; exact add_comm ..
