/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.VectorChromaticNumberBounds

/-!
# Tests for the bounds on the vector chromatic numbers

On the complete graph on three vertices, where the clique number and the chromatic number
are both `3`, `vectorChromaticNumber_completeGraph_three` uses all three bounds of
`SimpleGraph.vectorChromaticNumber_bounds` to force both vector chromatic numbers to equal
`3`.
-/

@[expose] public section

namespace MathlibExtTest.GraphTheory.VectorChromaticNumberBounds

theorem vectorChromaticNumber_completeGraph_three :
    (⊤ : SimpleGraph (Fin 3)).vectorChromaticNumber = 3 ∧
      (⊤ : SimpleGraph (Fin 3)).strictVectorChromaticNumber = 3 := by
  have hedge : ∃ i j, (⊤ : SimpleGraph (Fin 3)).Adj i j :=
    ⟨0, 1, (SimpleGraph.top_adj 0 1).mpr (by decide)⟩
  obtain ⟨h1, h2, h3⟩ :=
    SimpleGraph.vectorChromaticNumber_bounds (⊤ : SimpleGraph (Fin 3)) hedge
  have hclique : (⊤ : SimpleGraph (Fin 3)).cliqueNum = 3 := by
    rw [SimpleGraph.cliqueNum_top, Nat.card_eq_fintype_card, Fintype.card_fin]
  simp only [hclique, Nat.cast_ofNat] at h1
  simp only [SimpleGraph.chromaticNumber_top, Fintype.card_fin, Nat.cast_ofNat] at h3
  exact ⟨le_antisymm (h2.trans h3) h1, le_antisymm h3 (h1.trans h2)⟩

end MathlibExtTest.GraphTheory.VectorChromaticNumberBounds
