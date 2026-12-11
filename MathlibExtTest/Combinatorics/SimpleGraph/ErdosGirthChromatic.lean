/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.ErdosGirthChromatic

/-! # Consequences of the independence bound in the high-girth construction -/

namespace MathlibExtTest.GraphTheory.HighGirth

open SimpleGraph MathlibExt.Combinatorics.SimpleGraph.ErdosGirthChromaticWanted

-- The empty independent set forces a nonempty witness even at k = 0.
example : ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (F : SimpleGraph W), F.CliqueFree 3 := by
  obtain ⟨W, fW, F, tf, h⟩ := exists_triangleFree_independence_ratio 0
  have pos : 0 < Fintype.card W := by simpa using h ∅ (by simp)
  exact ⟨W, fW, Fintype.card_pos_iff.mp pos, F, tf⟩

-- Every neighborhood in a triangle-free graph is independent. The certificate bounds
-- even the largest degree, not just the chromatic number.
open Classical in
example (k : ℕ) : ∃ (W : Type) (_ : Fintype W) (F : SimpleGraph W), F.CliqueFree 3 ∧
    k * F.maxDegree < Fintype.card W := by
  classical
  obtain ⟨W, fW, F, tf, h⟩ := exists_triangleFree_independence_ratio k
  have pos : 0 < Fintype.card W := by simpa using h ∅ (by simp)
  let _ : Nonempty W := Fintype.card_pos_iff.mp pos
  obtain ⟨v, hv⟩ := F.exists_maximal_degree_vertex
  refine ⟨W, fW, F, tf, ?_⟩
  rw [hv, ← F.card_neighborFinset_eq_degree]
  exact h _ (by simpa only [F.coe_neighborFinset] using
    F.isIndepSet_neighborSet_of_triangleFree tf v)

end MathlibExtTest.GraphTheory.HighGirth
