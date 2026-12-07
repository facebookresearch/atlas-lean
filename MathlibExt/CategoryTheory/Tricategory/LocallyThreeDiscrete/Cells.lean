/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Tricategory.LocallyThreeDiscrete.Data

import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Coherence cells for the locally three-discrete tricategory

The four tricategory modifications are equality-induced 3-cells. After unwrapping their
`LocallyDiscrete` boundaries, their component equations are precisely bicategorical coherence.
Their naturality equations hold by uniqueness of parallel 3-cells in a locally discrete hom.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory

universe w v u

namespace LocallyThreeDiscrete

variable {B : Type u} [Bicategory.{w, v} B]

private theorem equalityThreeCells_eq {a b : LocallyThreeDiscrete B}
    {f g : a ⟶ b} {η θ : f ⟶ g} (Γ Δ : η ⟶ θ) : Γ = Δ :=
  @Subsingleton.elim (Discrete.Hom η.as θ.as)
    (Discrete.instSubsingletonDiscreteHom η θ) Γ Δ

/-! ## Component equalities -/

/-- The two pentagonator boundaries are equal by bicategorical coherence. -/
theorem pentagonator_eq {a b c d e : LocallyThreeDiscrete B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    TricategoryData.pentSrc f g h i = TricategoryData.pentTgt f g h i := by
  apply Discrete.ext
  simp only [TricategoryData.pentSrc, TricategoryData.pentTgt,
    twoCell_comp_as, whiskerRight₂_as, whiskerLeft₂_as, comp_as]
  simp only [associator_hom_app, comp_as]
  exact Bicategory.pentagon f.as g.as h.as i.as

/-- The unitor boundary is the identity by the bicategory triangle coherence. -/
theorem unitor_eq {a b c : LocallyThreeDiscrete B} (f : a ⟶ b) (g : b ⟶ c) :
    TricategoryData.unitSrc f g = 𝟙 (f ≫ g) := by
  apply Discrete.ext
  simp only [TricategoryData.unitSrc, twoCell_comp_as, whiskerRight₂_as,
    whiskerLeft₂_as, twoCell_id_as, comp_as]
  simp only [associator_hom_app, leftUnitor_hom_app, rightUnitor_inv_app]
  change (ρ_ f.as).inv ▷ g.as ≫ (α_ f.as (𝟙 b.as) g.as).hom ≫
    f.as ◁ (λ_ g.as).hom = 𝟙 (f.as ≫ g.as)
  rw [Bicategory.triangle_assoc_comp_left]
  simp only [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]

/-- The left-unitor comparison boundaries agree by bicategorical coherence. -/
theorem leftUnitorComp_eq {a b c : LocallyThreeDiscrete B} (f : a ⟶ b) (g : b ⟶ c) :
    TricategoryData.lUnitSrc f g = TricategoryData.lUnitTgt f g := by
  apply Discrete.ext
  simp only [TricategoryData.lUnitSrc, TricategoryData.lUnitTgt,
    twoCell_comp_as, whiskerRight₂_as, comp_as]
  simp only [leftUnitor_hom_app, associator_hom_app, comp_as]
  exact Bicategory.leftUnitor_whiskerRight f.as g.as

/-- The right-unitor comparison boundaries agree by bicategorical coherence. -/
theorem rightUnitorComp_eq {a b c : LocallyThreeDiscrete B} (f : a ⟶ b) (g : b ⟶ c) :
    TricategoryData.rUnitSrc f g = TricategoryData.rUnitTgt f g := by
  apply Discrete.ext
  simp only [TricategoryData.rUnitSrc, TricategoryData.rUnitTgt,
    twoCell_comp_as, whiskerLeft₂_as, comp_as]
  simp only [rightUnitor_inv_app, associator_hom_app, comp_as]
  exact Bicategory.whiskerLeft_rightUnitor_inv f.as g.as

/-! ## Tricategory cells -/

/-- The four equality-induced modifications of the locally three-discrete tricategory. -/
instance tricategoryCells : TricategoryCells.{w, w, v, u} (LocallyThreeDiscrete B) where
  pentagonator f g h i := eqToIso (pentagonator_eq f g h i)
  pentagonator_naturality := by
    intros
    exact equalityThreeCells_eq _ _
  unitor f g := eqToIso (unitor_eq f g)
  unitor_naturality := by
    intros
    exact equalityThreeCells_eq _ _
  leftUnitorComp f g := eqToIso (leftUnitorComp_eq f g)
  leftUnitorComp_naturality := by
    intros
    exact equalityThreeCells_eq _ _
  rightUnitorComp f g := eqToIso (rightUnitorComp_eq f g)
  rightUnitorComp_naturality := by
    intros
    exact equalityThreeCells_eq _ _

/-! ## Component projections -/

@[simp]
theorem pentagonator_hom {a b c d e : LocallyThreeDiscrete B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    (TricategoryCells.pentagonator f g h i).hom = eqToHom (pentagonator_eq f g h i) :=
  rfl

@[simp]
theorem unitor_hom {a b c : LocallyThreeDiscrete B} (f : a ⟶ b) (g : b ⟶ c) :
    (TricategoryCells.unitor f g).hom = eqToHom (unitor_eq f g) :=
  rfl

@[simp]
theorem leftUnitorComp_hom {a b c : LocallyThreeDiscrete B} (f : a ⟶ b) (g : b ⟶ c) :
    (TricategoryCells.leftUnitorComp f g).hom = eqToHom (leftUnitorComp_eq f g) :=
  rfl

@[simp]
theorem rightUnitorComp_hom {a b c : LocallyThreeDiscrete B} (f : a ⟶ b) (g : b ⟶ c) :
    (TricategoryCells.rightUnitorComp f g).hom = eqToHom (rightUnitorComp_eq f g) :=
  rfl

end LocallyThreeDiscrete

end CategoryTheory
