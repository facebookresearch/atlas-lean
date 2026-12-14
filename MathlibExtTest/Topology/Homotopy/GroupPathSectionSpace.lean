/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.GroupPathSectionSpace
import Mathlib.Tactic

noncomputable section
open TopCat ContinuousMap CategoryTheory Function PathFiberSection

-- A prescribed continuous loop field gives a unique strict section with exactly those readings.
example {X G : TopCat} [Group G] [IsTopologicalGroup G] (f : X ⟶ G)
    (s : {a : C(X, homotopyFiber f 1) // RightInverse a (homotopyFiberToTotal f 1)})
    (l : C(X, Path (1 : G) 1)) : ∃! r, sectionChart f s r = l := by
  exact ⟨(sectionChart f s).symm l, (sectionChart f s).apply_symm_apply l,
    fun r hr ↦ (sectionChart f s).injective (hr.trans ((sectionChart f s).apply_symm_apply l).symm)⟩

end
