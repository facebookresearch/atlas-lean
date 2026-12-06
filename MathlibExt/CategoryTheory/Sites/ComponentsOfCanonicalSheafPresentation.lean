/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Sites.ConnectedSheafifiedRepresentables
public import MathlibExt.CategoryTheory.Sites.SheafRepresentablePresentation

/-!
# Connected components of the canonical sheaf presentation

Applying connected components to the canonical presentation by sheafified representables
turns each object of the presentation diagram into a point. Transporting the resulting cocone
along the natural identification of these points gives a colimit cocone on the constant point
diagram indexed by the opposite of the sheaf's category of elements. Its leg at a section gives
the usual colimit class of that section.
-/

@[expose] public section

universe u v w

namespace CategoryTheory.Sheaf

open Limits Opposite

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.IsLocallyConnectedSite] [HasWeakSheafify J (Type (max w v))]
  [HasColimitsOfShape Cᵒᵖ (Type (max w v))]

/-- The image of the canonical sheaf presentation under `π₀`, with its diagram identified
with the constant point diagram. Its vertex is `π₀ X`; no colimits of the shape of the
category of elements are assumed. -/
@[implicit_reducible]
noncomputable def componentsElementsColimitCocone (X : Sheaf J (Type (max w v))) :
    ColimitCocone (Types.constPUnitFunctor.{max w v} X.obj.Elementsᵒᵖ) := by
  letI : (π₀.{u, v, max w v} J).IsLeftAdjoint := (π₀Adj J).isLeftAdjoint
  let P := (sheafifiedRepresentableColimitPresentation.{w} J X).map (π₀ J)
  let comparison : Types.constPUnitFunctor.{max w v} X.obj.Elementsᵒᵖ ≅ P.diag :=
    Functor.isoWhiskerLeft (Functor.Elements.π X.obj).leftOp
      (π₀SheafifiedUliftYonedaIso.{u, v, w} J).symm
  exact ⟨(P.changeDiag comparison).cocone, (P.changeDiag comparison).isColimit⟩

/-- The point at an element of the sheaf is sent to the colimit class of that section. -/
theorem componentsElementsColimitCocone_ι_apply (X : Sheaf J (Type (max w v)))
    (j : X.obj.Elementsᵒᵖ) :
    (componentsElementsColimitCocone.{u, v, w} J X).cocone.ι.app j PUnit.unit =
      colimit.ι X.obj j.unop.obj j.unop.val := by
  let P := sheafifiedRepresentableColimitPresentation.{w} J X
  let R := uliftYoneda.{w}.obj j.unop.obj.unop
  let e : R ⟶ X.obj := (Functor.Elements.uliftYonedaCocone.{w} X.obj).ι.app j
  let idSection : R.obj j.unop.obj := ULift.up (𝟙 j.unop.obj.unop)
  change (π₀ J).map (P.ι.app j)
    ((π₀SheafifiedUliftYonedaIso.{u, v, w} J).inv.app j.unop.obj.unop PUnit.unit) = _
  rw [π₀SheafifiedUliftYonedaIso_inv_app_unit]
  have hleg : toSheafify J R ≫ (P.ι.app j).hom = e := by
    dsimp only [P]
    rw [sheafifiedRepresentableColimitPresentation_ι]
    let i := (sheafificationNatIso J (Type (max w v))).app X
    have hi : toSheafify J X.obj ≫ i.inv.hom = 𝟙 X.obj :=
      congrArg (fun f ↦ f.hom) i.hom_inv_id
    change toSheafify J R ≫ (sheafifyMap J e ≫ i.inv.hom) = e
    rw [← toSheafify_naturality_assoc, hi, Category.comp_id]
  calc
    _ = colimit.ι X.obj j.unop.obj
        ((P.ι.app j).hom.app j.unop.obj ((toSheafify J R).app j.unop.obj idSection)) :=
      ConcreteCategory.congr_hom (colimit.ι_map (P.ι.app j).hom j.unop.obj) _
    _ = colimit.ι X.obj j.unop.obj (e.app j.unop.obj idSection) := by
      exact congrArg (colimit.ι X.obj j.unop.obj)
        (ConcreteCategory.congr_hom (NatTrans.congr_app hleg j.unop.obj) idSection)
    _ = _ := congrArg (colimit.ι X.obj j.unop.obj)
      (uliftYonedaEquiv.{w}.apply_symm_apply j.unop.val)

/-- The canonical colimit of the point diagram is isomorphic to `π₀ X`. The chosen colimit
can always be obtained from `componentsElementsColimitCocone`. -/
noncomputable def componentsElementsColimitIso (X : Sheaf J (Type (max w v)))
    [HasColimit (Types.constPUnitFunctor.{max w v} X.obj.Elementsᵒᵖ)] :
    colimit (Types.constPUnitFunctor.{max w v} X.obj.Elementsᵒᵖ) ≅ (π₀ J).obj X :=
  colimit.isoColimitCocone (componentsElementsColimitCocone.{u, v, w} J X)

/-- The comparison of colimits sends an element's point to its section class. -/
theorem componentsElementsColimitIso_hom_ι_apply (X : Sheaf J (Type (max w v)))
    [HasColimit (Types.constPUnitFunctor.{max w v} X.obj.Elementsᵒᵖ)] (j : X.obj.Elementsᵒᵖ) :
    (componentsElementsColimitIso.{u, v, w} J X).hom
        (colimit.ι (Types.constPUnitFunctor.{max w v} X.obj.Elementsᵒᵖ) j PUnit.unit) =
      colimit.ι X.obj j.unop.obj j.unop.val :=
  (ConcreteCategory.congr_hom
    (colimit.isoColimitCocone_ι_hom (componentsElementsColimitCocone.{u, v, w} J X) j)
    PUnit.unit).trans (componentsElementsColimitCocone_ι_apply.{u, v, w} J X j)

/-- The cocone legs are natural for the map of element categories induced by a morphism of
sheaves: applying the component map sends the leg at a section to the leg at its image. -/
theorem componentsElementsColimitCocone_ι_natural {X Y : Sheaf J (Type (max w v))}
    (f : X ⟶ Y) (j : X.obj.Elementsᵒᵖ) :
    (π₀ J).map f ((componentsElementsColimitCocone.{u, v, w} J X).cocone.ι.app j PUnit.unit) =
      (componentsElementsColimitCocone.{u, v, w} J Y).cocone.ι.app
        (f.hom.mapElements.op.obj j) PUnit.unit := by
  rw [componentsElementsColimitCocone_ι_apply, componentsElementsColimitCocone_ι_apply]
  exact ConcreteCategory.congr_hom (colimit.ι_map f.hom j.unop.obj) j.unop.val

end CategoryTheory.Sheaf
