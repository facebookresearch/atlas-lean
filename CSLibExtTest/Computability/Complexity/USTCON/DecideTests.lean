/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Decide
public meta import CSLibExt.Computability.Complexity.USTCON.Decide

/-! Tests for the components of Reingold's decision procedure. -/

open MathlibExt.Combinatorics

namespace Cslib.Complexity.USTCON.Tests

/-- A rotation map on `Fin 16` with labels `Fin 2` (a loop at every vertex; not an expander, so it
only exercises the code paths). -/
def loops16 : RotationMap (Fin (2 ^ 4)) (Fin 2) where
  rot p := p
  rot_rot _ := rfl

/-- A rotation map on `Fin 16` with labels `Fin 2`: the label `1` swaps the vertices `0` and `3`,
everything else is a loop (not an expander; it exercises the search). -/
def swap03 : RotationMap (Fin (2 ^ 4)) (Fin 2) where
  rot p := if p.2 = 1 then (if p.1 = 0 then 3 else if p.1 = 3 then 0 else p.1, 1) else p
  rot_rot := by decide

-- The search with one level and walks of length one. From `(dart 0, 0)`, the label `(1, 0)` takes
-- `swap03` to `3 = labelEquiv 2 ((0, 0), (1, 1))`, so the step of the squared dart graph follows the
-- partner label `(0, 0)` and then the loop `(1, 1)`: it ends at dart `1`, of value `1`.
#guard (labelEquiv 2).symm 3 = ((0, 0), (1, 1))
#guard reingoldSearch swap03 le_rfl 1 1 (3, [(0, 1)], 0, 1)
#guard !reingoldSearch swap03 le_rfl 1 1 (3, [(0, 1)], 0, 2)
#guard !reingoldSearch loops16 le_rfl 1 1 (3, [(0, 1)], 0, 1)
#guard reingoldSearch loops16 le_rfl 0 1 (3, [(0, 1)], 0, 1)

-- The label sequences and the pairing of labels.
#guard (labelLists [0, 1] 3).length = 8
#guard labelLists [0, 1] 2 = [[0, 0], [1, 0], [0, 1], [1, 1]]
#guard (allLabels 3).length = 9
#guard labelEquiv 2 ((1, 0), (1, 1)) = 11
#guard ((List.finRange 16).map fun k => labelEquiv 2 ((labelEquiv 2).symm k)) = List.finRange 16
-- The size parameters for `d = 2`, `c₀ = 1` and at most one edge.
#guard numLevels 2 1 1 = 16
#guard walkLength 2 1 1 = 66
-- Instances decided without a search: `s = t`, `s` or `t` out of range, and no valid dart of `s`.
#guard reingoldDecide loops16 le_rfl 1 (3, [(0, 1)], 2, 2)
#guard !reingoldDecide loops16 le_rfl 1 (3, [(0, 1)], 3, 3)
#guard !reingoldDecide loops16 le_rfl 1 (3, [(0, 1)], 0, 5)
#guard !reingoldDecide loops16 le_rfl 1 (3, [(0, 1)], 2, 0)
#guard !reingoldDecide loops16 le_rfl 1 (3, [(0, 7)], 0, 1)

end Cslib.Complexity.USTCON.Tests
