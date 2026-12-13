/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.TargetOppositeHomology
public import MathlibExt.Algebra.Homology.FiniteColumnProductRowTarget

/-!
# Exact target transport of unop homology and horizontal homology complexes

The comparison with homology in the opposite category commutes with an exact
additive target functor. Its components form the horizontal homology complex
comparison and retain the original row homology chart.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

attribute [local instance] preservesFiniteLimits_op preservesFiniteColimits_op

universe uD vD uE vE uI

namespace HomologicalComplex

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {I : Type uI} {c : ComplexShape I}
  (R : HomologicalComplex Dᵒᵖ c) (H : D ⥤ E) [H.Additive]

/-- Applying a target functor commutes with unop of a complex by identity components. -/
def mapUnopIso :
    (H.mapHomologicalComplex c.symm).obj R.unop ≅
      ((H.op.mapHomologicalComplex c).obj R).unop :=
  Hom.isoOfComponents (fun _ => Iso.refl _)
    (fun _ _ _ => by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])

variable [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- The canonical exact target comparison on the homology of the unop complex. -/
def mapUnopHomologyIso (i : I) :
    H.obj (R.unop.homology i) ≅ ((H.op.mapHomologicalComplex c).obj R).unop.homology i :=
  ((R.unop.sc i).mapHomologyIso H).symm ≪≫
    (homologyFunctor E c.symm i).mapIso (mapUnopIso R H)

/-- Exact target transport preserves the unop homology chart. -/
@[reassoc]
theorem map_homologyUnop_hom (i : I) :
    H.map (R.homologyUnop i).hom ≫ ((R.sc i).mapHomologyIso H.op).unop.hom =
      (mapUnopHomologyIso R H i).hom ≫
        (((H.op.mapHomologicalComplex c).obj R).homologyUnop i).hom := by
  have hn := congrArg Quiver.Hom.unop
    (ShortComplex.mapHomologyOpIso_hom (R.unop.sc i) H)
  have hc : (mapUnopIso R H).hom = 𝟙 ((H.mapHomologicalComplex c.symm).obj R.unop) := rfl
  simp only [mapUnopHomologyIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    hc, Functor.map_id, Category.comp_id]
  simpa only [homologyUnop, homologyOp, Iso.unop_hom, CategoryTheory.unop_comp,
    Functor.op_map, Quiver.Hom.unop_op] using hn

end HomologicalComplex

namespace HomologicalComplex₂

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ))
  (H : D ⥤ E) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

local notation "KH" => H.op.mapBicomplexInt K

/-- The canonical target comparisons form the original horizontal homology complex isomorphism. -/
def mapUnopHorizontalHomologyIso (q : ℤ) :
    (H.mapHomologicalComplex (.up ℤ)).obj (K.flip.verticalHomologyComplexOfShapes q).unop ≅
      (KH.flip.verticalHomologyComplexOfShapes q).unop :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p => (((K.flip.X p).sc q).mapHomologyIso H.op).unop)
    (fun p p' _ => by
      have h := ShortComplex.mapHomologyIso_hom_naturality
        ((shortComplexFunctor Dᵒᵖ (.down ℤ) q).map (K.flip.d p' p)) H.op
      simpa only [CategoryTheory.unop_comp, Functor.op_map, Quiver.Hom.unop_op] using
        congrArg Quiver.Hom.unop h)

@[simp]
theorem mapUnopHorizontalHomologyIso_hom_f (q p : ℤ) :
    (mapUnopHorizontalHomologyIso K H q).hom.f p =
      (((K.flip.X p).sc q).mapHomologyIso H.op).hom.unop := rfl

/-- The horizontal homology complex comparison retains the row homology-unop chart. -/
@[reassoc]
theorem mapUnopHorizontalHomologyIso_row (q p : ℤ) :
    H.map ((K.flip.X p).homologyUnop q).hom ≫
        (mapUnopHorizontalHomologyIso K H q).hom.f p =
      (mapHorizontalRowHomologyIso K H p q).hom ≫ ((KH.flip.X p).homologyUnop q).hom := by
  simpa only [mapUnopHorizontalHomologyIso_hom_f, mapHorizontalRowHomologyIso,
    mapUnopHomologyIso, mapHorizontalRowIso, mapUnopIso] using
      map_homologyUnop_hom (K.flip.X p) H q

end HomologicalComplex₂
