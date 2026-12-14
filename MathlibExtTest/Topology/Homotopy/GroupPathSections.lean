/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.GroupPathSections
import Mathlib.Tactic

noncomputable section
open TopCat ContinuousMap CategoryTheory Function PathFiberSection

-- A section really specifies paths with the two prescribed native endpoints, not just classes.
example {X G : TopCat} [One G] (f : X ⟶ G) (H : f.hom.Homotopy (.const X 1)) :
    ∃ s : C(X, homotopyFiber f 1), RightInverse s (homotopyFiberToTotal f 1) ∧
      ∀ x t, trace f (s x) t = H (t, x) := by
  let p := (H.toContinuousMap.comp ContinuousMap.prodSwap).curry
  let s := assembleFamily f (.id X) p H.apply_zero H.apply_one
  exact ⟨s, fun x ↦ assemble_base .., fun x t ↦ DFunLike.congr_fun
    (assemble_trace f (.id X) p H.apply_zero H.apply_one x) t⟩

end
