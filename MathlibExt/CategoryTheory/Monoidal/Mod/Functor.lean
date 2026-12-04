/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Transport of monoid actions

For monoidal categories with independent object and morphism universes, a lax monoidal functor
`F` sends an action `γ : R ⊗ X ⟶ X` to `μ[F,R,X] ≫ F.map γ`. The acting monoid is the native
image monoid. A fully faithful oplax monoidal functor pulls back an action by taking the preimage
of `δ[F,R,X] ≫ γ`; its acting monoid is the native pulled-back monoid.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory
open scoped MonObj CategoryTheory.Obj

namespace CategoryTheory.Functor

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- For a lax monoidal functor `F : C ⥤ D` and a monoid `R` acting on `X` in the monoidal
category `C`, the image action on `F.obj X` is `μ[F,R,X] ≫ F.map γ[R,X]`, over the native image
monoid `F.obj R`. Its unit law is `(η[F.obj R] ▷ F.obj X) ≫ γ = (λ_ _).hom`, and its associative
law is `(μ[F.obj R] ▷ F.obj X) ≫ γ = (α_ _ _ _).hom ≫ (F.obj R ◁ γ) ≫ γ`. -/
@[reducible]
def mapModObj (F : C ⥤ D) [F.LaxMonoidal]
    (R X : C) [MonObj R] [ModObj R X] : ModObj (F.obj R) (F.obj X) where
  smul := LaxMonoidal.μ F R X ≫ F.map (ModObj.smul (M := R) (X := X))
  one_smul := by
    change ((LaxMonoidal.ε F ≫ F.map (MonObj.one (X := R))) ▷ F.obj X) ≫
      LaxMonoidal.μ F R X ≫ F.map (ModObj.smul (M := R) (X := X)) =
        (λ_ (F.obj X)).hom
    rw [comp_whiskerRight, Category.assoc, LaxMonoidal.μ_natural_left_assoc, ← F.map_comp,
      ModObj.one_smul_self]
    exact (LaxMonoidal.left_unitality F X).symm
  mul_smul := by
    change ((LaxMonoidal.μ F R R ≫ F.map (MonObj.mul (X := R))) ▷ F.obj X) ≫
        LaxMonoidal.μ F R X ≫ F.map (ModObj.smul (M := R) (X := X)) =
      (α_ (F.obj R) (F.obj R) (F.obj X)).hom ≫
        (F.obj R ◁ (LaxMonoidal.μ F R X ≫ F.map (ModObj.smul (M := R) (X := X)))) ≫
        LaxMonoidal.μ F R X ≫ F.map (ModObj.smul (M := R) (X := X))
    rw [comp_whiskerRight]
    simp only [Category.assoc]
    rw [LaxMonoidal.μ_natural_left_assoc, ← F.map_comp, ModObj.mul_smul_self,
      F.map_comp, F.map_comp]
    slice_lhs 1 3 => rw [LaxMonoidal.associativity]
    rw [MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rw [LaxMonoidal.μ_natural_right_assoc]

/-- For an equivariant arrow `f : X ⟶ Y` between `R`-actions in a monoidal category, its image
under a lax monoidal functor is equivariant for the image actions, with carrier `F.map f`. -/
lemma mapModObj_hom (F : C ⥤ D) [F.LaxMonoidal]
    {R X Y : C} [MonObj R] [ModObj R X] [ModObj R Y]
    (f : X ⟶ Y) [IsModHom R f] :
    letI := mapModObj F R X
    letI := mapModObj F R Y
    IsModHom (F.obj R) (F.map f) := by
  let := mapModObj F R X
  let := mapModObj F R Y
  constructor
  change (LaxMonoidal.μ F R X ≫ F.map (ModObj.smul (M := R) (X := X))) ≫ F.map f =
    (F.obj R ◁ F.map f) ≫ LaxMonoidal.μ F R Y ≫
      F.map (ModObj.smul (M := R) (X := Y))
  rw [Category.assoc, ← F.map_comp, IsModHom.smul_hom, F.map_comp]
  exact (LaxMonoidal.μ_natural_right_assoc F R f
    (F.map (ModObj.smul (M := R) (X := Y)))).symm

/-- For a fully faithful oplax monoidal `F : C ⥤ D`, a monoid on `F.obj R` and an action
on `F.obj X` give an action on `X` over `hF.monObj R`, with arrow
`hF.preimage (δ[F,R,X] ≫ γ[F.obj R,F.obj X])`. The unit and associativity laws are those of
`ModObj`; no Cartesian or braided structure is required. -/
@[reducible]
def FullyFaithful.pullbackModObj {F : C ⥤ D} [F.OplaxMonoidal] (hF : F.FullyFaithful)
    (R X : C) [MonObj (F.obj R)] [ModObj (F.obj R) (F.obj X)] :
    letI := hF.monObj R
    ModObj R X := by
  letI := hF.monObj R
  refine
    { smul := hF.preimage (OplaxMonoidal.δ F R X ≫
        ModObj.smul (M := F.obj R) (X := F.obj X))
      one_smul := hF.map_injective ?_
      mul_smul := hF.map_injective ?_ }
  · simp only [F.map_comp, hF.map_preimage]
    change F.map ((hF.preimage (OplaxMonoidal.η F ≫
        MonObj.one (X := F.obj R))) ▷ X) ≫ OplaxMonoidal.δ F R X ≫
        ModObj.smul (M := F.obj R) (X := F.obj X) = F.map (λ_ X).hom
    rw [← OplaxMonoidal.δ_natural_left_assoc, hF.map_preimage, comp_whiskerRight]
    simp only [Category.assoc]
    slice_lhs 3 4 => rw [ModObj.one_smul_self]
    exact OplaxMonoidal.left_unitality_hom F X
  · simp only [F.map_comp, hF.map_preimage]
    change F.map ((hF.preimage (OplaxMonoidal.δ F R R ≫
        MonObj.mul (X := F.obj R))) ▷ X) ≫ OplaxMonoidal.δ F R X ≫
        ModObj.smul (M := F.obj R) (X := F.obj X) = _
    rw [← OplaxMonoidal.δ_natural_left_assoc, hF.map_preimage, comp_whiskerRight]
    simp only [Category.assoc]
    slice_lhs 3 4 => rw [ModObj.mul_smul_self]
    slice_lhs 1 3 => rw [OplaxMonoidal.oplax_associativity]
    change _ = F.map (α_ R R X).hom ≫
      F.map (R ◁ hF.preimage (OplaxMonoidal.δ F R X ≫
        ModObj.smul (M := F.obj R) (X := F.obj X))) ≫ OplaxMonoidal.δ F R X ≫
        ModObj.smul (M := F.obj R) (X := F.obj X)
    slice_rhs 2 3 => rw [← OplaxMonoidal.δ_natural_right]
    rw [hF.map_preimage, MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]

end CategoryTheory.Functor
