/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Adapted from `SyntheticGeometry/Topos/SheafRepresentablePresentation.lean`
(Apache License 2.0). Authors: @toskua
-/

module

public import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda
public import Mathlib.CategoryTheory.Limits.Presentation
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Subcanonical

/-!
# Representable colimit presentations of sheaves

On any site with weak sheafification, a sheaf is a colimit of sheafified
representables, indexed by the opposite category of elements of its underlying
presheaf. On a subcanonical site the representables themselves are sheaves.
Their canonical cocone is colimiting even after applying the sheaf inclusion;
this construction requires no sheafification assumption.

The underlying-presheaf statement concerns this particular cocone. It does not
assert that the sheaf inclusion preserves arbitrary colimits.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.Sheaf

open Limits Opposite

universe w v u

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- The opposite category of elements presents every sheaf by sheafified
representables on a site with weak sheafification. -/
def sheafifiedRepresentableColimitPresentation
    [HasWeakSheafify J (Type (max w v))]
    (X : Sheaf J (Type (max w v))) :
    ColimitPresentation X.obj.Elementsᵒᵖ X :=
  let P : ColimitPresentation X.obj.Elementsᵒᵖ X.obj :=
    { diag := (Functor.Elements.π X.obj).leftOp ⋙ CategoryTheory.uliftYoneda.{w}
      ι := (Functor.Elements.uliftYonedaCocone X.obj).ι
      isColimit := Functor.Elements.isColimitUliftYonedaCocone X.obj }
  (P.map (presheafToSheaf J (Type (max w v)))).ofIso
    ((sheafificationNatIso J (Type (max w v))).app X).symm

/-- A sheafified presentation leg is the sheafification of the raw Yoneda leg,
followed by the sheafification counit. -/
theorem sheafifiedRepresentableColimitPresentation_ι
    [HasWeakSheafify J (Type (max w v))]
    (X : Sheaf J (Type (max w v))) (j : X.obj.Elementsᵒᵖ) :
    (sheafifiedRepresentableColimitPresentation J X).ι.app j =
      (presheafToSheaf J (Type (max w v))).map
        ((Functor.Elements.uliftYonedaCocone X.obj).ι.app j) ≫
      (sheafificationNatIso J (Type (max w v))).inv.app X := rfl

variable [J.Subcanonical]

/-- The canonical cocone of represented sheaves whose legs are the sections
indexing the opposite category of elements. -/
def representableCocone (X : Sheaf J (Type (max w v))) :
    Cocone ((Functor.Elements.π X.obj).leftOp ⋙ J.uliftYoneda.{w}) where
  pt := X
  ι.app j := J.uliftYonedaEquiv.symm j.unop.val
  ι.naturality j k f := by
    change J.uliftYoneda.map f.unop.hom.unop ≫
        J.uliftYonedaEquiv.symm k.unop.val =
      J.uliftYonedaEquiv.symm j.unop.val ≫ 𝟙 X
    rw [Category.comp_id, J.uliftYonedaEquiv_symm_naturality_left]
    congr 1
    exact f.unop.map_val

/-- Forgetting the represented-sheaf cocone recovers Mathlib's colimiting
category-of-elements cocone of presheaves. -/
def representableCoconeIsColimitUnderlying (X : Sheaf J (Type (max w v))) :
    IsColimit ((sheafToPresheaf J (Type (max w v))).mapCocone
      (representableCocone J X)) :=
  Functor.Elements.isColimitUliftYonedaCocone X.obj

/-- Every sheaf on a subcanonical site is canonically a colimit of represented
sheaves, without a sheafification or target-wide colimit hypothesis. -/
def representableColimitPresentation (X : Sheaf J (Type (max w v))) :
    ColimitPresentation X.obj.Elementsᵒᵖ X where
  diag := (Functor.Elements.π X.obj).leftOp ⋙ J.uliftYoneda.{w}
  ι := (representableCocone J X).ι
  isColimit := isColimitOfReflects (sheafToPresheaf J (Type (max w v)))
    (representableCoconeIsColimitUnderlying J X)

/-- A presentation leg, viewed as a presheaf morphism, is the raw Yoneda leg
preceded by the represented-sheaf comparison. -/
theorem representableColimitPresentation_ι_hom
    (X : Sheaf J (Type (max w v))) (j : X.obj.Elementsᵒᵖ) :
    ((representableColimitPresentation J X).ι.app j).hom =
      (J.uliftYonedaCompSheafToPresheaf.{w}.app j.unop.obj.unop).hom ≫
        (Functor.Elements.uliftYonedaCocone X.obj).ι.app j := by
  change CategoryTheory.uliftYonedaEquiv.symm j.unop.val =
    𝟙 _ ≫ CategoryTheory.uliftYonedaEquiv.symm j.unop.val
  exact (Category.id_comp _).symm

/-- Each leg represents exactly the section indexing that leg. -/
@[simp]
theorem representableColimitPresentation_ι_uliftYonedaEquiv
    (X : Sheaf J (Type (max w v))) (j : X.obj.Elementsᵒᵖ) :
    J.uliftYonedaEquiv ((representableColimitPresentation J X).ι.app j) =
      j.unop.val :=
  J.uliftYonedaEquiv.apply_symm_apply _

/-- The inverse Yoneda equivalence reconstructs the actual presentation leg. -/
@[simp]
theorem representableColimitPresentation_ι_eq
    (X : Sheaf J (Type (max w v))) (j : X.obj.Elementsᵒᵖ) :
    (representableColimitPresentation J X).ι.app j =
      J.uliftYonedaEquiv.symm j.unop.val := rfl

/-- The underlying cocone of this presentation is colimiting in presheaves.
This requires no preservation assumption on the sheaf inclusion. -/
def representableColimitPresentationIsColimitUnderlying
    (X : Sheaf J (Type (max w v))) :
    IsColimit ((sheafToPresheaf J (Type (max w v))).mapCocone
      (representableColimitPresentation J X).cocone) :=
  representableCoconeIsColimitUnderlying J X

/-- Maps of sheaves carry presentation legs to the legs indexed by their
images under the induced map on categories of elements. -/
@[reassoc]
theorem representableColimitPresentation_ι_natural
    {X Y : Sheaf J (Type (max w v))} (f : X ⟶ Y)
    (j : X.obj.Elementsᵒᵖ) :
    (representableColimitPresentation J X).ι.app j ≫ f =
      (representableColimitPresentation J Y).ι.app
        ((NatTrans.mapElements f.hom).op.obj j) :=
  J.uliftYonedaEquiv_symm_naturality_right _ f j.unop.val

/-- The leg indexed by the identity section of a represented sheaf is its
identity morphism. -/
@[simp]
theorem representableColimitPresentation_uliftYoneda_identity (n : C) :
    let X := J.uliftYoneda.{w}.obj n
    let j : X.obj.Elementsᵒᵖ :=
      op (Functor.elementsMk _ (op n) (ULift.up.{w, v} (𝟙 n)))
    (representableColimitPresentation J X).ι.app j = 𝟙 X := by
  dsimp only
  apply J.uliftYonedaEquiv.injective
  rw [representableColimitPresentation_ι_uliftYonedaEquiv]
  exact (J.uliftYonedaEquiv_uliftYoneda_map (𝟙 n)).symm.trans
    (congrArg J.uliftYonedaEquiv (J.uliftYoneda.map_id n))

/-- The colimit descent morphism has the sections prescribed by its cocone
legs. This computes the descent map on every represented probe. -/
theorem representableColimitPresentation_desc_section
    (X : Sheaf J (Type (max w v)))
    (s : Cocone (representableColimitPresentation J X).diag)
    (j : X.obj.Elementsᵒᵖ) :
    ((representableColimitPresentation J X).isColimit.desc s).hom.app
        j.unop.obj j.unop.val = J.uliftYonedaEquiv (s.ι.app j) := by
  let P := representableColimitPresentation J X
  let d := P.isColimit.desc s
  let leg : J.uliftYoneda.{w}.obj j.unop.obj.unop ⟶ X := P.ι.app j
  calc
    d.hom.app j.unop.obj j.unop.val =
        d.hom.app j.unop.obj (J.uliftYonedaEquiv leg) :=
      congrArg (fun x ↦ d.hom.app j.unop.obj x)
        (representableColimitPresentation_ι_uliftYonedaEquiv J X j).symm
    _ = J.uliftYonedaEquiv (leg ≫ d) := (J.uliftYonedaEquiv_comp leg d).symm
    _ = J.uliftYonedaEquiv (s.ι.app j) :=
      congrArg J.uliftYonedaEquiv (P.isColimit.fac s j)

end CategoryTheory.Sheaf
