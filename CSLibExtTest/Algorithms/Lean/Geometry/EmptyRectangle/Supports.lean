/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.EmptyRectangle.Supports
import Mathlib.Tactic.NormNum

/-! An inclusion-maximal rectangle need not have maximum area. -/

namespace AxisRectangle.TestsSupports
open AxisRectangle
open Cslib.Algorithms.Lean.EmptyRectangle

private abbrev box : Frame ℚ := ((0,10),(0,10))
private abbrev leftBox : Frame ℝ := ((0,2),(0,10))
private abbrev rightBox : Frame ℝ := ((2,10),(0,10))
example : Maximal box {(2,2)} leftBox ∧ Feasible box {(2,2)} rightBox ∧
    area leftBox < area rightBox := by
  have feasible : Feasible box {(2,2)} leftBox := by
    norm_num [Feasible,Ordered,Encloses,lift,Inside,box,leftBox]
  refine ⟨(maximal_iff_supported feasible (by norm_num [leftBox]) (by norm_num [leftBox])).mpr ?_,
    ?_,?_⟩
  · norm_num [Horizontal,box,leftBox]
  · norm_num [Feasible,Ordered,Encloses,lift,Inside,box,rightBox]
  · norm_num [area,leftBox,rightBox]

-- A positive rectangle beyond the right wall has no feasible superrectangle. The raw
-- non-enlargement predicate holds, although this rectangle is neither feasible nor supported.
private abbrev unitBox : Frame ℚ := ((0,1),(0,1))
private abbrev outside : Frame ℝ := ((2,3),(0,1))
example : Maximal unitBox ∅ outside ∧ ¬ Feasible unitBox ∅ outside ∧
    ¬ Horizontal unitBox.swap (∅ : Finset (ℚ × ℚ)) outside.swap := by
  refine ⟨?_, ?_, ?_⟩
  · intro S feasible inc
    have bad := inc.2.1.trans feasible.2.1.2.1
    norm_num [outside, unitBox, lift] at bad
  · norm_num [Feasible, Encloses, Ordered, lift, unitBox, outside]
  · norm_num [Horizontal, unitBox, outside]

end AxisRectangle.TestsSupports
