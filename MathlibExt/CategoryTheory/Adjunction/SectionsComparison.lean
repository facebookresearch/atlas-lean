/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Mates with an identity functor on one side

For adjunctions `c₁ ⊣ Γ₁` and `c₂ ⊣ Γ₂`, a map `c₂ ⟶ c₁ ⋙ L`
induces a comparison `Γ₁ ⟶ L ⋙ Γ₂`. The comparison is the mate of
the constant-functor map. Its two transpose identities determine it uniquely.
This construction does not require the constant-functor map to be invertible.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Functor

universe uA vA uC vC uD vD

namespace CategoryTheory.Adjunction

variable {A : Type uA} {C : Type uC} {D : Type uD}
  [Category.{vA} A] [Category.{vC} C] [Category.{vD} D]
  {c₁ : A ⥤ C} {Γ₁ : C ⥤ A} {c₂ : A ⥤ D} {Γ₂ : D ⥤ A}
  (a₁ : c₁ ⊣ Γ₁) (a₂ : c₂ ⊣ Γ₂) (L : C ⥤ D)

/-- For adjunctions `c₁ ⊣ Γ₁` and `c₂ ⊣ Γ₂`, the mates correspondence with
the identity functor on their common source identifies transformations
`c₂ ⟶ c₁ ⋙ L` with transformations `Γ₁ ⟶ L ⋙ Γ₂`. -/
abbrev mateIdEquiv : (c₂ ⟶ c₁ ⋙ L) ≃ (Γ₁ ⟶ L ⋙ Γ₂) :=
  ((Iso.homCongr c₂.leftUnitor (Iso.refl (c₁ ⋙ L))).symm).trans
    ((CategoryTheory.mateEquiv a₁ a₂).trans
      (Iso.homCongr Γ₁.rightUnitor (Iso.refl (L ⋙ Γ₂))))

/-- The mate of `e : c₂ ⟶ c₁ ⋙ L` is a transformation `Γ₁ ⟶ L ⋙ Γ₂`. -/
def mateId (e : c₂ ⟶ c₁ ⋙ L) : Γ₁ ⟶ L ⋙ Γ₂ :=
  Γ₁.rightUnitor.inv ≫
    CategoryTheory.mateEquiv (G := 𝟭 A) (H := L) a₁ a₂ (c₂.leftUnitor.hom ≫ e)

private theorem mateId_eq_equiv (e : c₂ ⟶ c₁ ⋙ L) :
    a₁.mateId a₂ L e = a₁.mateIdEquiv a₂ L e := by
  simp only [mateId, mateIdEquiv, Equiv.trans_apply,
    Iso.homCongr_symm, Iso.homCongr_apply, Iso.symm_hom, Iso.symm_inv,
    Iso.refl_hom, Iso.refl_inv, Category.comp_id]

/-- For every object `X : C`, applying `c₂` to the mate component and
composing with the counit of `c₂ ⊣ Γ₂` equals
`e.app (Γ₁.obj X) ≫ L.map (a₁.counit.app X)`. -/
@[reassoc]
theorem mateId_counit (e : c₂ ⟶ c₁ ⋙ L) (X : C) :
    c₂.map ((a₁.mateId a₂ L e).app X) ≫ a₂.counit.app (L.obj X) =
      e.app (Γ₁.obj X) ≫ L.map (a₁.counit.app X) := by
  have h := CategoryTheory.mateEquiv_counit (G := 𝟭 A) (H := L) a₁ a₂
    (c₂.leftUnitor.hom ≫ e) X
  dsimp only [Functor.id_obj, Functor.comp_obj] at h
  simpa only [mateId, mateIdEquiv, Equiv.trans_apply,
    Iso.homCongr_symm, Iso.homCongr_apply, Iso.symm_hom, Iso.symm_inv,
    Iso.refl_hom, Iso.refl_inv, Functor.id_obj, Functor.comp_obj,
    Functor.leftUnitor_hom_app,
    Functor.rightUnitor_inv_app,
    NatTrans.comp_app, Functor.whiskerRight_app, Functor.id_map,
    Category.id_comp, Category.comp_id] using h

/-- At `X : A`, the first adjunction unit followed by the mate component
equals the second adjunction unit followed by `Γ₂.map (e.app X)`. -/
@[reassoc]
theorem mateId_unit (e : c₂ ⟶ c₁ ⋙ L) (X : A) :
    a₁.unit.app X ≫ (a₁.mateId a₂ L e).app (c₁.obj X) =
      a₂.unit.app X ≫ Γ₂.map (e.app X) := by
  have h := CategoryTheory.unit_mateEquiv (G := 𝟭 A) (H := L) a₁ a₂
    (c₂.leftUnitor.hom ≫ e) X
  dsimp only [Functor.id_obj, Functor.comp_obj] at h
  simpa only [mateId, mateIdEquiv, Equiv.trans_apply,
    Iso.homCongr_symm, Iso.homCongr_apply, Iso.symm_hom, Iso.symm_inv,
    Iso.refl_hom, Iso.refl_inv, Functor.id_obj, Functor.comp_obj,
    Functor.leftUnitor_hom_app,
    Functor.rightUnitor_inv_app,
    NatTrans.comp_app, Functor.whiskerRight_app, Functor.id_map,
    Category.id_comp, Category.comp_id] using h

/-- The inverse hom-equivalence of `c₂ ⊣ Γ₂` sends the mate component
at `X : C` to `e.app (Γ₁.obj X) ≫ L.map (a₁.counit.app X)`. -/
theorem mateId_transpose (e : c₂ ⟶ c₁ ⋙ L) (X : C) :
    (a₂.homEquiv (Γ₁.obj X) (L.obj X)).symm
        ((a₁.mateId a₂ L e).app X) =
      e.app (Γ₁.obj X) ≫ L.map (a₁.counit.app X) := by
  simpa only [Adjunction.homEquiv_counit] using a₁.mateId_counit a₂ L e X

/-- The mate component at `X : C` is the transpose under `c₂ ⊣ Γ₂`
of `e.app (Γ₁.obj X) ≫ L.map (a₁.counit.app X)`. -/
theorem mateId_app (e : c₂ ⟶ c₁ ⋙ L) (X : C) :
    (a₁.mateId a₂ L e).app X =
      a₂.homEquiv (Γ₁.obj X) (L.obj X)
        (e.app (Γ₁.obj X) ≫ L.map (a₁.counit.app X)) := by
  exact (a₂.homEquiv _ _).symm.injective
    ((a₁.mateId_transpose a₂ L e X).trans
      ((a₂.homEquiv _ _).symm_apply_apply _).symm)

/-- A transformation `β : Γ₁ ⟶ L ⋙ Γ₂` whose counit transpose agrees
with that of `e` is the mate of `e`. -/
theorem mateId_unique (e : c₂ ⟶ c₁ ⋙ L) (β : Γ₁ ⟶ L ⋙ Γ₂)
    (hβ : ∀ X : C,
      c₂.map (β.app X) ≫ a₂.counit.app (L.obj X) =
        e.app (Γ₁.obj X) ≫ L.map (a₁.counit.app X)) :
    β = a₁.mateId a₂ L e := by
  ext X
  apply (a₂.homEquiv _ _).symm.injective
  have h : (a₂.homEquiv _ _).symm (β.app X) =
      e.app (Γ₁.obj X) ≫ L.map (a₁.counit.app X) := by
    simpa only [Adjunction.homEquiv_counit] using hβ X
  exact h.trans
    (a₁.mateId_transpose a₂ L e X).symm

/-- The map sending a transformation `c₂ ⟶ c₁ ⋙ L` to its mate
`Γ₁ ⟶ L ⋙ Γ₂` is injective. -/
theorem mateId_injective :
    Function.Injective (a₁.mateId a₂ L) := by
  intro e e' h
  apply (a₁.mateIdEquiv a₂ L).injective
  exact (mateId_eq_equiv a₁ a₂ L e).symm.trans
    (h.trans (mateId_eq_equiv a₁ a₂ L e'))

/-- Every transformation `Γ₁ ⟶ L ⋙ Γ₂` is the mate of a unique
transformation `c₂ ⟶ c₁ ⋙ L`. -/
theorem mateId_existsUnique (β : Γ₁ ⟶ L ⋙ Γ₂) :
    ∃! e : c₂ ⟶ c₁ ⋙ L, a₁.mateId a₂ L e = β := by
  let E := a₁.mateIdEquiv a₂ L
  refine ⟨E.symm β, ?_, ?_⟩
  · exact (mateId_eq_equiv a₁ a₂ L (E.symm β)).trans (E.apply_symm_apply β)
  · intro e he
    exact E.injective ((mateId_eq_equiv a₁ a₂ L e).symm.trans
      (he.trans (E.apply_symm_apply β).symm))

end CategoryTheory.Adjunction
