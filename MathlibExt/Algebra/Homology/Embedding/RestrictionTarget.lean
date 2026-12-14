/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Restriction homology and target functors

An additive functor commutes with restriction of a complex along an embedding.
If it preserves homology, this comparison intertwines the restriction homology
isomorphism with the canonical homology comparison. The embedding indices and
their predecessor and successor identifications are retained.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

universe uD vD uE vE uI uJ

namespace HomologicalComplex

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {I : Type uI} {J : Type uJ} {c : ComplexShape I} {c' : ComplexShape J}
  (X : HomologicalComplex D c') (H : D ⥤ E) [H.Additive]
  (e : c.Embedding c') [e.IsRelIff]

/-- Applying an additive functor commutes with restriction, by identity components. -/
def mapRestrictionIso :
    (H.mapHomologicalComplex c).obj (X.restriction e) ≅
      ((H.mapHomologicalComplex c').obj X).restriction e :=
  Hom.isoOfComponents (fun _ => Iso.refl _)
    (fun _ _ _ => by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])

@[simp]
theorem mapRestrictionIso_hom_f (j : I) :
    (mapRestrictionIso X H e).hom.f j = 𝟙 (H.obj (X.X (e.f j))) := rfl

@[simp]
theorem mapRestrictionIso_inv_f (j : I) :
    (mapRestrictionIso X H e).inv.f j = 𝟙 (H.obj (X.X (e.f j))) := rfl

variable [H.PreservesHomology]

/-- The canonical homology comparison commutes with restriction homology at the specified indices. -/
@[reassoc]
theorem map_restrictionHomologyIso_hom
    (i j k : I) (hi : c.prev j = i) (hk : c.next j = k)
    {i' j' k' : J} (hi' : e.f i = i') (hj' : e.f j = j') (hk' : e.f k = k')
    (hip : c'.prev j' = i') (hkp : c'.next j' = k') :
    H.map (X.restrictionHomologyIso e i j k hi hk hi' hj' hk' hip hkp).hom ≫
        ((X.sc j').mapHomologyIso H).inv =
      (((X.restriction e).sc j).mapHomologyIso H).inv ≫
        homologyMap (mapRestrictionIso X H e).hom j ≫
          (((H.mapHomologicalComplex c').obj X).restrictionHomologyIso
            e i j k hi hk hi' hj' hk' hip hkp).hom := by
  let Y := (H.mapHomologicalComplex c').obj X
  let a := (X.restriction e).isoSc' i j k hi hk ≪≫
    restriction.sc'Iso X e i j k hi' hj' hk' hip hkp ≪≫ (X.isoSc' i' j' k' hip hkp).symm
  let b := (Y.restriction e).isoSc' i j k hi hk ≪≫
    restriction.sc'Iso Y e i j k hi' hj' hk' hip hkp ≪≫ (Y.isoSc' i' j' k' hip hkp).symm
  have hindex {s t : J} (h : s = t) :
      H.map (X.XIsoOfEq h).inv = (Y.XIsoOfEq h).inv := by
    subst t
    simp only [XIsoOfEq_rfl, Iso.refl_inv, Functor.map_id]
  have hsc : H.mapShortComplex.map a.hom =
      (shortComplexFunctor E c j).map (mapRestrictionIso X H e).hom ≫ b.hom := by
    subst i k i' j' k'
    apply ShortComplex.Hom.ext
    · simpa [a, b, Y, mapRestrictionIso, HomologicalComplex.isoSc',
        restriction.sc'Iso, restrictionXIso] using hindex hip
    · simp [a, b, Y, mapRestrictionIso, HomologicalComplex.isoSc',
        restriction.sc'Iso, restrictionXIso]
    · simpa [a, b, Y, mapRestrictionIso, HomologicalComplex.isoSc',
        restriction.sc'Iso, restrictionXIso] using hindex hkp
  have hnat := ShortComplex.mapHomologyIso_inv_naturality a.hom H
  rw [hsc] at hnat
  simpa only [a, b, Y, restrictionHomologyIso, homologyIsoSc', Iso.trans_hom,
    Iso.symm_hom, ShortComplex.homologyMapIso_hom, ShortComplex.homologyMapIso_inv,
    ShortComplex.homologyMap_comp, homologyMap, Category.assoc] using hnat

end HomologicalComplex
