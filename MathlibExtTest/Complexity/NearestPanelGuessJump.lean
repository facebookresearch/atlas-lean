/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NearestPanelGuessJump
import Mathlib.Tactic

-- Enumerate the three tickets in each iid panel. On opposite sides of the
-- size-three threshold the better positive representative changes from the
-- interior of the central cell to the outer cell; compare actual distances.
example :
    let law := fun (m c d : ℕ) => [(0,m),(d,c),(2*d,m)]
    let gap := fun x y : ℕ => (max x y-min x y)^2
    let cost := fun m c d x => ((law m c d).flatMap fun a => (law m c d).flatMap fun b =>
      (law m c d).map fun t => a.2*b.2*t.2*min (gap x a.1) (min (gap x b.1) (gap x t.1))).sum
    cost 1 1 9 11<cost 1 1 9 15 ∧ cost 2 1 125 215<cost 2 1 125 173 ∧
      cost 2 1 125 35=cost 2 1 125 215 := by decide
