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

public import MathlibExt.CategoryTheory.Tricategory.LocallyThreeDiscrete.Cells

/-!
# The locally three-discrete tricategory

Every bicategory determines a tricategory whose 3-cells are equality cells. The three remaining
tricategory axioms hold by uniqueness of parallel 3-cells. This file also exposes the existing
`IsLocallyDiscrete`, `IsDiscrete`, and `Subsingleton` consequences used by obstruction arguments.
-/

@[expose] public section

namespace CategoryTheory

universe w v u

namespace LocallyThreeDiscrete

variable {B : Type u} [Bicategory.{w, v} B]

private theorem equalityThreeCells_eq {a b : LocallyThreeDiscrete B}
    {f g : a ⟶ b} {η θ : f ⟶ g} (Γ Δ : η ⟶ θ) : Γ = Δ :=
  @Subsingleton.elim (Discrete.Hom η.as θ.as)
    (Discrete.instSubsingletonDiscreteHom η θ) Γ Δ

/-- The locally three-discrete elevation of an arbitrary bicategory is a tricategory. -/
instance tricategory : Tricategory.{w, w, v, u} (LocallyThreeDiscrete B) where
  __ := LocallyThreeDiscrete.tricategoryCells
  k5 := by
    intros
    exact equalityThreeCells_eq _ _
  unit_left := by
    intros
    exact equalityThreeCells_eq _ _
  unit_right := by
    intros
    exact equalityThreeCells_eq _ _

/-! ## Local discreteness and thinness -/

/-- Every hom-bicategory of the elevation is locally discrete. -/
theorem hom_isLocallyDiscrete (a b : LocallyThreeDiscrete B) :
    Bicategory.IsLocallyDiscrete (a ⟶ b) :=
  inferInstanceAs (Bicategory.IsLocallyDiscrete (LocallyDiscrete (a.as ⟶ b.as)))

/-- The category of 3-cells between parallel 2-cells is discrete. -/
theorem twoCellHom_isDiscrete {a b : LocallyThreeDiscrete B} (f g : a ⟶ b) :
    IsDiscrete (f ⟶ g) :=
  inferInstanceAs (IsDiscrete (Discrete (f.as ⟶ g.as)))

/-- Parallel 3-cells in the elevation form a subsingleton. -/
theorem threeCell_subsingleton {a b : LocallyThreeDiscrete B}
    {f g : a ⟶ b} (η θ : f ⟶ g) :
    Subsingleton (η ⟶ θ) :=
  Discrete.instSubsingletonDiscreteHom η θ

/-- Any two parallel 3-cells in the elevation are equal. -/
theorem threeCell_eq {a b : LocallyThreeDiscrete B}
    {f g : a ⟶ b} {η θ : f ⟶ g} (Γ Δ : η ⟶ θ) : Γ = Δ :=
  equalityThreeCells_eq Γ Δ

end LocallyThreeDiscrete

end CategoryTheory
