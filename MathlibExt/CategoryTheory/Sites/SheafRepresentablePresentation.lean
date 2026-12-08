/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda
public import Mathlib.CategoryTheory.Limits.Presentation
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Subcanonical

/-!
# Representable colimit presentations of sheaves

With `HasWeakSheafify J (Type (max w v))`, any `X : Sheaf J (Type (max w v))` is a colimit
of sheafified universe-raised representables, indexed by the opposite category of elements of
`X.obj`. On a subcanonical site, the represented sheaves themselves give a colimit
presentation with the same index and legs `J.uliftYonedaEquiv.symm j.unop.val`; this requires
no sheafification hypothesis, and the same cocone stays colimiting after `sheafToPresheaf`.

The underlying-presheaf statement concerns this particular cocone. It does not assert that the
sheaf inclusion preserves arbitrary colimits.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.Sheaf

open Limits Opposite

universe w v u

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- With `HasWeakSheafify J (Type (max w v))`, the opposite category of elements
of `X.obj` presents `X` by the diagram
`(Functor.Elements.π X.obj).leftOp ⋙ uliftYoneda ⋙ presheafToSheaf J`.
Its leg at `j` is `(presheafToSheaf J).map (uliftYonedaEquiv.symm j.unop.val)`
followed by `(sheafificationNatIso J).inv.app X`, the sheafification counit
at `X`. No subcanonicity is required. -/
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

/-- With `HasWeakSheafify J (Type (max w v))`, the leg at `j` of the sheafified presentation
is `(presheafToSheaf J).map ((Functor.Elements.uliftYonedaCocone X.obj).ι.app j)` followed
by `(sheafificationNatIso J (Type (max w v))).inv.app X`. -/
theorem sheafifiedRepresentableColimitPresentation_ι
    [HasWeakSheafify J (Type (max w v))]
    (X : Sheaf J (Type (max w v))) (j : X.obj.Elementsᵒᵖ) :
    (sheafifiedRepresentableColimitPresentation J X).ι.app j =
      (presheafToSheaf J (Type (max w v))).map
        ((Functor.Elements.uliftYonedaCocone X.obj).ι.app j) ≫
      (sheafificationNatIso J (Type (max w v))).inv.app X := rfl

variable [J.Subcanonical]

/-- On a subcanonical site, the cocone indexed by `X.obj.Elementsᵒᵖ` has
vertex `X : Sheaf J (Type (max w v))`, diagram
`(Functor.Elements.π X.obj).leftOp ⋙ J.uliftYoneda`, and leg at `j` equal to
`J.uliftYonedaEquiv.symm j.unop.val`. No sheafification is required. -/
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

/-- On a subcanonical site, applying `sheafToPresheaf J (Type (max w v))` to
the represented-sheaf cocone of `X` yields a colimiting presheaf cocone. Its
diagram is the universe-raised Yoneda diagram over `X.obj.Elementsᵒᵖ`, with
vertex `X.obj` and inverse-Yoneda legs. No sheafification is required. -/
def representableCoconeIsColimitUnderlying (X : Sheaf J (Type (max w v))) :
    IsColimit ((sheafToPresheaf J (Type (max w v))).mapCocone
      (representableCocone J X)) :=
  Functor.Elements.isColimitUliftYonedaCocone X.obj

/-- On a subcanonical site, `X : Sheaf J (Type (max w v))` is presented by
`(Functor.Elements.π X.obj).leftOp ⋙ J.uliftYoneda`, with leg at `j` equal to
`J.uliftYonedaEquiv.symm j.unop.val`. The index is `X.obj.Elementsᵒᵖ`.
No sheafification or category-wide colimit hypothesis is required. -/
def representableColimitPresentation (X : Sheaf J (Type (max w v))) :
    ColimitPresentation X.obj.Elementsᵒᵖ X where
  diag := (Functor.Elements.π X.obj).leftOp ⋙ J.uliftYoneda.{w}
  ι := (representableCocone J X).ι
  isColimit := isColimitOfReflects (sheafToPresheaf J (Type (max w v)))
    (representableCoconeIsColimitUnderlying J X)

/-- On a subcanonical site, for `X : Sheaf J (Type (max w v))`, the underlying presheaf
morphism of the presentation leg at `j` is the component at `j.unop.obj.unop` of
`J.uliftYonedaCompSheafToPresheaf` followed by the Yoneda cocone leg
`(Functor.Elements.uliftYonedaCocone X.obj).ι.app j`. -/
theorem representableColimitPresentation_ι_hom
    (X : Sheaf J (Type (max w v))) (j : X.obj.Elementsᵒᵖ) :
    ((representableColimitPresentation J X).ι.app j).hom =
      (J.uliftYonedaCompSheafToPresheaf.{w}.app j.unop.obj.unop).hom ≫
        (Functor.Elements.uliftYonedaCocone X.obj).ι.app j := by
  change CategoryTheory.uliftYonedaEquiv.symm j.unop.val =
    𝟙 _ ≫ CategoryTheory.uliftYonedaEquiv.symm j.unop.val
  exact (Category.id_comp _).symm

/-- On a subcanonical site, `J.uliftYonedaEquiv` sends the presentation leg at `j` to the
section `j.unop.val` indexing it. -/
@[simp]
theorem representableColimitPresentation_ι_uliftYonedaEquiv
    (X : Sheaf J (Type (max w v))) (j : X.obj.Elementsᵒᵖ) :
    J.uliftYonedaEquiv ((representableColimitPresentation J X).ι.app j) =
      j.unop.val :=
  J.uliftYonedaEquiv.apply_symm_apply _

/-- On a subcanonical site, the presentation leg at `j` equals
`J.uliftYonedaEquiv.symm j.unop.val`. -/
@[simp]
theorem representableColimitPresentation_ι_eq
    (X : Sheaf J (Type (max w v))) (j : X.obj.Elementsᵒᵖ) :
    (representableColimitPresentation J X).ι.app j =
      J.uliftYonedaEquiv.symm j.unop.val := rfl

/-- On a subcanonical site, for `f : X ⟶ Y`, the leg of `X` at `j` followed by `f` is the
leg of `Y` at `(NatTrans.mapElements f.hom).op.obj j`. -/
@[reassoc]
theorem representableColimitPresentation_ι_natural
    {X Y : Sheaf J (Type (max w v))} (f : X ⟶ Y)
    (j : X.obj.Elementsᵒᵖ) :
    (representableColimitPresentation J X).ι.app j ≫ f =
      (representableColimitPresentation J Y).ι.app
        ((NatTrans.mapElements f.hom).op.obj j) :=
  J.uliftYonedaEquiv_symm_naturality_right _ f j.unop.val

/-- On a subcanonical site, for `n : C`, the presentation leg of the represented sheaf
`J.uliftYoneda.obj n` at the element given by `𝟙 n` is the identity of that sheaf. -/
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

/-- On a subcanonical site, for a cocone `s` over the presentation diagram, the descended map
`X ⟶ s.pt` sends the section `j.unop.val` at `j.unop.obj` to `J.uliftYonedaEquiv (s.ι.app j)`. -/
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
