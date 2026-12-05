/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.TensorCoend

/-!
# Original augmented tensor-coend maps and complete comparison naturality

An augmentation of the coefficient diagram to the constant diagram on `A`
induces a map from its tensor coend to `A` after choosing an isomorphism
`(T.obj A).obj (K.obj t) ≅ A` at a terminal index `t`. The generator formula
records this choice. The carrier realization comparison is natural in the
coefficient diagram.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
universe uJ vJ uS vS uC vC uD vD
open CategoryTheory Opposite
namespace CategoryTheory.Limits.TensorCoend
variable {J : Type uJ} [Category.{vJ} J] {S : Type uS} [Category.{vS} S]
  {C : Type uC} [Category.{vC} C] (T : C ⥤ S ⥤ C) (K : J ⥤ S)
  [∀ F : Jᵒᵖ ⥤ J ⥤ C, HasCoend F]

/-- The map from the tensor coend of `X` to `A` induced by `p`, using the chosen
identification `u` at the terminal index `t`. -/
def augmentationTo (X : Jᵒᵖ ⥤ C) (A : C) (p : X ⟶ (Functor.const Jᵒᵖ).obj A)
    (t : J) (ht : IsTerminal t) (u : (T.obj A).obj (K.obj t) ≅ A) :
    (functor T K).obj X ⟶ A :=
  (functor T K).map p ≫ (constantIso T K A t ht ≪≫ u).hom

/-- On the generator at `j`, the augmentation applies the coefficient map `p.app (op j)`,
then the weight map along `ht.from j`, and finally the chosen `u.hom`. -/
@[reassoc]
theorem augmentationTo_ι (X : Jᵒᵖ ⥤ C) (A : C)
    (p : X ⟶ (Functor.const Jᵒᵖ).obj A) (t : J) (ht : IsTerminal t)
    (u : (T.obj A).obj (K.obj t) ≅ A) (j : J) :
    coend.ι ((diagram T K).obj X) j ≫ augmentationTo T K X A p t ht u =
      (T.map (p.app (op j))).app (K.obj j) ≫
        (T.obj A).map (K.map (ht.from j)) ≫ u.hom := by
  dsimp only [augmentationTo]
  erw [Iso.trans_hom]
  calc
    _ = (T.map (p.app (op j))).app (K.obj j) ≫
      (coend.ι ((diagram T K).obj ((Functor.const Jᵒᵖ).obj A)) j ≫
        (constantIso T K A t ht).hom) ≫ u.hom := by
        erw [← Category.assoc, map_ι]
        simp only [Category.assoc]
    _ = _ := by erw [constantIso_ι]

section Comparison
variable {D : Type uD} [Category.{vD} D] (G : C ⥤ D) (T' : D ⥤ S ⥤ D)
  (e : T ⋙ (Functor.whiskeringRight S C D).obj G ≅ G ⋙ T')
  [∀ F : Jᵒᵖ ⥤ J ⥤ D, HasCoend F]
  [∀ F : Jᵒᵖ ⥤ J ⥤ C, PreservesColimit (multispanIndexCoend F).multispan G]
  (R : (Jᵒᵖ ⥤ D) ⥤ D) (r : functor T' K ≅ R)

/-- The full carrier realization comparison composes with the constructed coend forget iso. -/
def comparisonIso (X : Jᵒᵖ ⥤ C) :
    G.obj ((functor T K).obj X) ≅ R.obj (X ⋙ G) :=
  forgetIso T K G T' e X ≪≫ r.app (X ⋙ G)

/-- Every original coefficient arrow preserves both entire constructed comparison directions. -/
theorem comparisonIso_naturality {X Y : Jᵒᵖ ⥤ C} (f : X ⟶ Y) :
    G.map ((functor T K).map f) ≫ (comparisonIso T K G T' e R r Y).hom =
      (comparisonIso T K G T' e R r X).hom ≫ R.map (Functor.whiskerRight f G) := by
  have h := forgetIso_naturality T K G T' e f
  have h' := r.hom.naturality (Functor.whiskerRight f G)
  change G.map ((functor T K).map f) ≫
      ((forgetIso T K G T' e Y).hom ≫ r.hom.app (Y ⋙ G)) =
    ((forgetIso T K G T' e X).hom ≫ r.hom.app (X ⋙ G)) ≫
      R.map (Functor.whiskerRight f G)
  rw [← Category.assoc, h, Category.assoc, h', ← Category.assoc]

end Comparison
end CategoryTheory.Limits.TensorCoend
