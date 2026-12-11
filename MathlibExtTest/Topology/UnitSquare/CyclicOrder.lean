/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.UnitSquare.CyclicOrder
import Mathlib.Tactic.NormNum

@[expose] public section

open UnitSquare Set
open scoped unitInterval

namespace UnitSquareCyclicOrderTest

-- All four points are strictly inside the bottom side, given by their actual coordinates.
-- The order below also wraps around the chosen origin between its second and third entries.
private noncomputable def botPoint (x : ℝ) : I × I := (projIcc 0 1 zero_le_one x, 0)

example : BoundaryCyclic (botPoint (3/5)) (botPoint (4/5)) (botPoint (1/5)) (botPoint (2/5)) := by
  refine ⟨6/5, 7/5, 8/5, 9/5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    Or.inr (Or.inr (Or.inl ?_))⟩
  norm_num [botPoint, perimeter, Prod.ext_iff, Subtype.ext_iff, coe_projIcc]

end UnitSquareCyclicOrderTest
