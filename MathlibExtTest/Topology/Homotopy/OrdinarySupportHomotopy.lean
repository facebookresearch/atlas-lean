/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.OrdinarySupportHomotopy
import Mathlib.Tactic

noncomputable section
open Set Function Filter Topology HomotopyGroup WeakProduct

-- Two prescribed families of classes are multiplied coordinatewise, without a commutativity
-- assumption in degree one and without a finite-support assumption on either family.
example {ι : Type*} [Countable ι] (X : ι → Type*) [∀ i, TopologicalSpace (X i)]
    (b : ∀ i, X i) (u v : ∀ i, π_ 1 (X i) (b i)) :
    ∃ a c : π_ 1 (ordinary X b) (base X b), ∀ i,
      mapOfEq (read X b i) (read_base X b i) (a * c) = u i * v i := by
  obtain ⟨e, he⟩ := ordinary_coordinates X b 0
  refine ⟨e.symm u, e.symm v, fun i ↦ ?_⟩
  rw [← he, map_mul, e.apply_symm_apply, e.apply_symm_apply]; rfl

end
