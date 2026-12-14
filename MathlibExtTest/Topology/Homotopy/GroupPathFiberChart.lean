/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.GroupPathFiberChart
import Mathlib.Tactic

noncomputable section
open TopCat ContinuousMap CategoryTheory Function PathFiberSection

-- Starting at the distinguished section and using two loops in succession multiplies to
-- its right; the base coordinate and the entire parametrized path are read without quotienting.
example {X G : TopCat} [Group G] [IsTopologicalGroup G] (f : X ⟶ G)
    (s : {a : C(X, homotopyFiber f 1) // RightInverse a (homotopyFiberToTotal f 1)})
    (x : X) (l m : Path (1 : G) 1) :
    ∃ z : homotopyFiber f 1, homotopyFiberToTotal f 1 z = x ∧
      ∀ t, trace f z t = trace f (s.val x) t * l t * m t := by
  let p : Path (1 : G) 1 := (l.mul m).cast (mul_one 1).symm (mul_one 1).symm
  refine ⟨(chart f s).symm (x, p), chart_symm_base .., fun t ↦ ?_⟩
  rw [chart_symm_trace, mul_assoc]; rfl

end
