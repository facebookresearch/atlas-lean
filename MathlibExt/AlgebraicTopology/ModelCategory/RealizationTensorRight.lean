/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.TensorCoend
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# Realization commutes with a fixed right tensor factor

For a scalar tensor represented by tensoring on the left, the representing maps and the
monoidal associator construct its interchange with a fixed right tensor factor. Right tensor
preserves coends in a braided closed category. The resulting realization isomorphism has both
of its maps specified on the original standard-simplex generators.

This is the point-set comparison from the original Formal-Math represented realization
construction; it does not assert a binary comparison of two varying simplicial diagrams.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u v w

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed BraidedCategory

namespace HomotopicalAlgebra.RealizationTensorRight

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {T : SSet.{w} ⥤ C ⥤ C} {W : SSet.{w} ⥤ C} (e : W ⋙ tensoringLeft C ≅ T)

/-- The actual scalar interchange is inverse representation, associator, and representation. -/
def interchange (K : SSet.{w}) (X A : C) :
    (T.obj K).obj X ⊗ A ≅ (T.obj K).obj (X ⊗ A) :=
  (tensorRight A).mapIso ((e.app K).app X).symm ≪≫ (α_ (W.obj K) X A) ≪≫
    (e.app K).app (X ⊗ A)

/-- The tensor interchange retains the original forward representing maps. -/
theorem interchange_hom (K : SSet.{w}) (X A : C) : (interchange e K X A).hom =
    (e.inv.app K).app X ▷ A ≫ (α_ (W.obj K) X A).hom ≫ (e.hom.app K).app (X ⊗ A) := rfl

/-- The inverse tensor interchange uses the inverse of the same associator and representation. -/
theorem interchange_inv (K : SSet.{w}) (X A : C) : (interchange e K X A).inv =
    (e.inv.app K).app (X ⊗ A) ≫ ((α_ (W.obj K) X A).inv ≫ (e.hom.app K).app X ▷ A) := by
  simp only [interchange, Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv, Category.assoc]
  rfl

/-- Coefficient interchange is natural in the weight and in the original diagram coefficient. -/
def coefficientIso (A : C) :
    T.flip ⋙ (Functor.whiskeringRight SSet.{w} C C).obj (tensorRight A) ≅
      tensorRight A ⋙ T.flip :=
  NatIso.ofComponents (fun X => NatIso.ofComponents (fun K => interchange e K X A) (by
    intro K K' k
    have hi (Z : C) : (T.map k).app Z ≫ (e.inv.app K').app Z =
        (e.inv.app K).app Z ≫ W.map k ▷ Z := by
      exact congrArg (fun η => η.app Z) (e.inv.naturality k)
    have hh (Z : C) : W.map k ▷ Z ≫ (e.hom.app K').app Z =
        (e.hom.app K).app Z ≫ (T.map k).app Z := by
      exact congrArg (fun η => η.app Z) (e.hom.naturality k)
    change (T.map k).app X ▷ A ≫ (interchange e K' X A).hom =
      (interchange e K X A).hom ≫ (T.map k).app (X ⊗ A)
    simp only [interchange_hom, Category.assoc]
    rw [← comp_whiskerRight_assoc, hi, comp_whiskerRight_assoc,
      associator_naturality_left_assoc, hh])) (by
    intro X Y f
    apply NatTrans.ext
    funext K
    change (T.obj K).map f ▷ A ≫ (interchange e K Y A).hom =
      (interchange e K X A).hom ≫ (T.obj K).map (f ▷ A)
    have hi := (e.inv.app K).naturality f
    change (T.obj K).map f ≫ (e.inv.app K).app Y =
      (e.inv.app K).app X ≫ W.obj K ◁ f at hi
    have hh := (e.hom.app K).naturality (f ▷ A)
    change W.obj K ◁ (f ▷ A) ≫ (e.hom.app K).app (Y ⊗ A) =
      (e.hom.app K).app (X ⊗ A) ≫ (T.obj K).map (f ▷ A) at hh
    simp only [interchange_hom, Category.assoc]
    rw [← comp_whiskerRight_assoc, hi, comp_whiskerRight_assoc,
      associator_naturality_middle_assoc, hh])

/-- The scalar interchange also respects arbitrary maps of the fixed right tensor factor. -/
theorem interchange_right_naturality (K : SSet.{w}) (X : C) {A A' : C} (g : A ⟶ A') :
    (T.obj K).obj X ◁ g ≫ (interchange e K X A').hom =
      (interchange e K X A).hom ≫ (T.obj K).map (X ◁ g) := by
  have hh := (e.hom.app K).naturality (X ◁ g)
  change W.obj K ◁ (X ◁ g) ≫ (e.hom.app K).app (X ⊗ A') =
    (e.hom.app K).app (X ⊗ A) ≫ (T.obj K).map (X ◁ g) at hh
  simp only [interchange_hom, Category.assoc]
  rw [whisker_exchange_assoc]
  change (e.inv.app K).app X ▷ A ≫ (W.obj K ⊗ X) ◁ g ≫ _ = _
  rw [associator_naturality_right_assoc, hh]

variable [BraidedCategory C] [MonoidalClosed C]
  [∀ F : SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ C, HasCoend F]

local notation "Real" => TensorCoend.functor T.flip SSet.stdSimplex
local notation "Gen" => TensorCoend.diagram T.flip SSet.stdSimplex

local instance (A : C) : PreservesColimitsOfSize.{0, 0} (tensorRight A) :=
  ((ihom.adjunction A).ofNatIsoLeft (tensorLeftIsoTensorRight A)).leftAdjoint_preservesColimits

/-- Realization commutes with tensoring each original coefficient on the right by `A`. -/
def iso (A : C) (X : SimplicialObject C) :
    (Real).obj X ⊗ A ≅ (Real).obj (X ⋙ tensorRight A) :=
  TensorCoend.forgetIso T.flip SSet.stdSimplex (tensorRight A) T.flip (coefficientIso e A) X

/-- The forward comparison sends each tensored coend injection by the scalar interchange. -/
@[reassoc]
theorem hom_ι (A : C) (X : SimplicialObject C) (j : SimplexCategory) :
    coend.ι ((Gen).obj X) j ▷ A ≫ (iso e A X).hom =
      (interchange e (SSet.stdSimplex.obj j) (X.obj (op j)) A).hom ≫
        coend.ι ((Gen).obj (X ⋙ tensorRight A)) j :=
  TensorCoend.forgetIso_ι T.flip SSet.stdSimplex (tensorRight A) T.flip (coefficientIso e A) X j

/-- The inverse comparison returns the original injection using the inverse interchange. -/
@[reassoc]
theorem inv_ι (A : C) (X : SimplicialObject C) (j : SimplexCategory) :
    coend.ι ((Gen).obj (X ⋙ tensorRight A)) j ≫ (iso e A X).inv =
      (interchange e (SSet.stdSimplex.obj j) (X.obj (op j)) A).inv ≫
        coend.ι ((Gen).obj X) j ▷ A := by
  apply (cancel_mono (iso e A X).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hom_ι,
    Iso.inv_hom_id_assoc]

/-- Naturality in an arbitrary morphism of the original simplicial diagrams. -/
theorem hom_naturality (A : C) {X Y : SimplicialObject C} (f : X ⟶ Y) :
    (Real).map f ▷ A ≫ (iso e A Y).hom =
      (iso e A X).hom ≫ (Real).map (Functor.whiskerRight f (tensorRight A)) :=
  TensorCoend.forgetIso_naturality T.flip SSet.stdSimplex (tensorRight A) T.flip
    (coefficientIso e A) f

/-- Naturality in the fixed factor uses the original pointwise right tensor transformation. -/
theorem right_naturality (X : SimplicialObject C) {A A' : C} (g : A ⟶ A') :
    (Real).obj X ◁ g ≫ (iso e A' X).hom =
      (iso e A X).hom ≫ (Real).map (Functor.whiskerLeft X ((tensoringRight C).map g)) := by
  apply coendMap_hom_ext (tensorRight A) ((Gen).obj X)
  intro j
  change coend.ι ((Gen).obj X) j ▷ A ≫ coend ((Gen).obj X) ◁ g ≫ (iso e A' X).hom =
    coend.ι ((Gen).obj X) j ▷ A ≫ (iso e A X).hom ≫
      (Real).map (Functor.whiskerLeft X ((tensoringRight C).map g))
  rw [← whisker_exchange_assoc (coend.ι ((Gen).obj X) j) g,
    hom_ι e A' X j, hom_ι_assoc e A X j, TensorCoend.map_ι]
  change _ = (interchange e (SSet.stdSimplex.obj j) (X.obj (op j)) A).hom ≫
    (T.obj (SSet.stdSimplex.obj j)).map (X.obj (op j) ◁ g) ≫ _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun h => h ≫ coend.ι ((Gen).obj (X ⋙ tensorRight A')) j)
      (interchange_right_naturality e (SSet.stdSimplex.obj j) (X.obj (op j)) g)).trans
      (Category.assoc _ _ _))

end HomotopicalAlgebra.RealizationTensorRight
