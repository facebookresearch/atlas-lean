/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Sections comparisons from constant-functor maps

For adjunctions `c₁ ⊣ Γ₁` and `c₂ ⊣ Γ₂`, a map `c₂ ⟶ c₁ ⋙ L`
induces a comparison `Γ₁ ⟶ L ⋙ Γ₂`. The comparison is the native mate of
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

/-- Native mates identify constant-functor maps with sections comparisons. -/
def sectionsComparisonEquiv : (c₂ ⟶ c₁ ⋙ L) ≃ (Γ₁ ⟶ L ⋙ Γ₂) :=
  ((Iso.homCongr c₂.leftUnitor (Iso.refl (c₁ ⋙ L))).symm).trans
    ((CategoryTheory.mateEquiv a₁ a₂).trans
      (Iso.homCongr Γ₁.rightUnitor (Iso.refl (L ⋙ Γ₂))))

/-- A raw constant-functor map induces the corresponding sections comparison. -/
def sectionsComparison (e : c₂ ⟶ c₁ ⋙ L) : Γ₁ ⟶ L ⋙ Γ₂ :=
  a₁.sectionsComparisonEquiv a₂ L e

/-- Transposing the sections comparison by the second adjunction returns the
constant map followed by the image of the first counit. -/
@[reassoc]
theorem sectionsComparison_counit (e : c₂ ⟶ c₁ ⋙ L) (X : C) :
    c₂.map ((a₁.sectionsComparison a₂ L e).app X) ≫ a₂.counit.app (L.obj X) =
      e.app (Γ₁.obj X) ≫ L.map (a₁.counit.app X) := by
  have h := CategoryTheory.mateEquiv_counit (G := 𝟭 A) (H := L) a₁ a₂
    (c₂.leftUnitor.hom ≫ e) X
  dsimp only [Functor.id_obj, Functor.comp_obj] at h
  simpa only [sectionsComparison, sectionsComparisonEquiv, Equiv.trans_apply,
    Iso.homCongr_symm, Iso.homCongr_apply, Iso.symm_hom, Iso.symm_inv,
    Iso.refl_hom, Iso.refl_inv, Functor.id_obj, Functor.comp_obj,
    Functor.leftUnitor_hom_app,
    Functor.rightUnitor_inv_app,
    NatTrans.comp_app, Functor.whiskerRight_app, Functor.id_map,
    Category.id_comp, Category.comp_id] using h

/-- The first adjunction unit followed by the sections comparison is the second
unit followed by the image of the raw constant-functor map. -/
@[reassoc]
theorem sectionsComparison_unit (e : c₂ ⟶ c₁ ⋙ L) (X : A) :
    a₁.unit.app X ≫ (a₁.sectionsComparison a₂ L e).app (c₁.obj X) =
      a₂.unit.app X ≫ Γ₂.map (e.app X) := by
  have h := CategoryTheory.unit_mateEquiv (G := 𝟭 A) (H := L) a₁ a₂
    (c₂.leftUnitor.hom ≫ e) X
  dsimp only [Functor.id_obj, Functor.comp_obj] at h
  simpa only [sectionsComparison, sectionsComparisonEquiv, Equiv.trans_apply,
    Iso.homCongr_symm, Iso.homCongr_apply, Iso.symm_hom, Iso.symm_inv,
    Iso.refl_hom, Iso.refl_inv, Functor.id_obj, Functor.comp_obj,
    Functor.leftUnitor_hom_app,
    Functor.rightUnitor_inv_app,
    NatTrans.comp_app, Functor.whiskerRight_app, Functor.id_map,
    Category.id_comp, Category.comp_id] using h

/-- Under the native hom-equivalence, the sections comparison transposes to its
actual counit formula. -/
theorem sectionsComparison_transpose (e : c₂ ⟶ c₁ ⋙ L) (X : C) :
    (a₂.homEquiv (Γ₁.obj X) (L.obj X)).symm
        ((a₁.sectionsComparison a₂ L e).app X) =
      e.app (Γ₁.obj X) ≫ L.map (a₁.counit.app X) := by
  simpa only [Adjunction.homEquiv_counit] using a₁.sectionsComparison_counit a₂ L e X

/-- The component is the native transpose of the raw constant map followed by
the image of the first counit. -/
theorem sectionsComparison_app (e : c₂ ⟶ c₁ ⋙ L) (X : C) :
    (a₁.sectionsComparison a₂ L e).app X =
      a₂.homEquiv (Γ₁.obj X) (L.obj X)
        (e.app (Γ₁.obj X) ≫ L.map (a₁.counit.app X)) := by
  exact (a₂.homEquiv _ _).symm.injective
    ((a₁.sectionsComparison_transpose a₂ L e X).trans
      ((a₂.homEquiv _ _).symm_apply_apply _).symm)

/-- Any natural comparison with the same actual transpose formula is this mate. -/
theorem sectionsComparison_unique (e : c₂ ⟶ c₁ ⋙ L) (β : Γ₁ ⟶ L ⋙ Γ₂)
    (hβ : ∀ X : C,
      c₂.map (β.app X) ≫ a₂.counit.app (L.obj X) =
        e.app (Γ₁.obj X) ≫ L.map (a₁.counit.app X)) :
    β = a₁.sectionsComparison a₂ L e := by
  ext X
  apply (a₂.homEquiv _ _).symm.injective
  have h : (a₂.homEquiv _ _).symm (β.app X) =
      e.app (Γ₁.obj X) ≫ L.map (a₁.counit.app X) := by
    simpa only [Adjunction.homEquiv_counit] using hβ X
  exact h.trans
    (a₁.sectionsComparison_transpose a₂ L e X).symm

/-- The comparison is unique because the native mates correspondence is injective. -/
theorem sectionsComparison_injective :
    Function.Injective (a₁.sectionsComparison a₂ L) :=
  (a₁.sectionsComparisonEquiv a₂ L).injective

/-- Every sections comparison has a unique raw constant-functor transpose. -/
theorem sectionsComparison_existsUnique (β : Γ₁ ⟶ L ⋙ Γ₂) :
    ∃! e : c₂ ⟶ c₁ ⋙ L, a₁.sectionsComparison a₂ L e = β := by
  let E := a₁.sectionsComparisonEquiv a₂ L
  refine ⟨E.symm β, E.apply_symm_apply β, ?_⟩
  intro e he
  exact E.injective (he.trans (E.apply_symm_apply β).symm)

end CategoryTheory.Adjunction
