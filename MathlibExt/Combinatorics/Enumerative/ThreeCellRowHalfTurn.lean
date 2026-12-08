/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GridCylinderTorusTilings

/-!
# Finite enumeration of half-turn tilings on the three-cell row

The half-turn on the `1 × 3` grid exchanges the endpoints and preserves the middle cell. For
finitely many tile designs with decidable equality, this reduces the fixed-tiling condition for
any design permutation to three equations on labels. The equations can be used to enumerate all
fixed tilings, even when the permutation is not an involution.

## References

* Peter Kagey and William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
  Journal of Integer Sequences 27 (2024), Article 24.6.1, proof of Theorem 22, equation (3) (p. 14),
  for the action of the half-turn on cells.
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Kagey/kagey6.pdf>
-/

namespace MetaMathlibExt

/-- **Fixed tilings of the three-cell row by enumeration.** For a finite type of tile designs with
decidable equality and any design permutation `σ`, the fixed count under the half-turn of the
`1 × 3` grid is the number of assignments whose endpoint designs are exchanged by `σ` and whose
middle design is fixed by `σ`. -/
public theorem fixedTilingCount_cellR2_one_three_eq_card {T : Type*} [Fintype T] [DecidableEq T]
    (σ : Equiv.Perm T) :
    fixedTilingCount (cellR2 1 3) σ =
      Fintype.card {F : ZMod 1 × ZMod 3 → T //
        F (0, 2) = σ (F (0, 0)) ∧ F (0, 1) = σ (F (0, 1)) ∧ F (0, 0) = σ (F (0, 2))} := by
  have h0 : cellR2 1 3 (0, 0) = (0, 2) := by decide
  have h1 : cellR2 1 3 (0, 1) = (0, 1) := by decide
  have h2 : cellR2 1 3 (0, 2) = (0, 0) := by decide
  rw [fixedTilingCount]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun F => ?_)
  refine ⟨fun h => ⟨h0 ▸ h (0, 0), h1 ▸ h (0, 1), h2 ▸ h (0, 2)⟩, ?_⟩
  rintro ⟨hf0, hf1, hf2⟩ ⟨x, y⟩
  have hx : x = 0 := Subsingleton.elim _ _
  subst x
  have hy : ∀ y : ZMod 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
  rcases hy y with rfl | rfl | rfl
  · simpa only [h0] using hf0
  · simpa only [h1] using hf1
  · simpa only [h2] using hf2

end MetaMathlibExt
