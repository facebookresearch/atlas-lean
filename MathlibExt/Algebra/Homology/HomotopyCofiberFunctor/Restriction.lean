/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.Functor
public import MathlibExt.Algebra.Homology.Embedding.RestrictionHomotopyCofiber

/-!
# Arbitrary-shape naturality of cofiber restriction

The canonical restriction isomorphism of native cofibers is natural for
all strict squares along an outgoing-closed, relation-reflecting embedding.
The resulting natural isomorphism uses the arbitrary-shape cofiber arrow
functor and has no predecessor assumption in either shape. The existing
object comparison and its closure hypothesis remain unchanged.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w w'

namespace HomologicalComplex.homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasBinaryBiproducts C]
  {ι : Type w} {ι' : Type w'} {c : ComplexShape ι} {c' : ComplexShape ι'}
  [DecidableRel c.Rel] [DecidableRel c'.Rel]
  (e : c.Embedding c') [e.IsTruncGE]

/-- The same canonical object comparison is natural for every strict
square, with no predecessor hypothesis on either complex shape. -/
@[reassoc]
theorem restrictionIso_naturality_anyShape
    {φ ψ : Arrow (HomologicalComplex C c')} (a : φ ⟶ ψ) :
    HomologicalComplex.restrictionMap (mapArrowHomAnyShape a) e ≫
      (restrictionIso ψ.hom e).hom =
        (restrictionIso φ.hom e).hom ≫
          mapArrowHomAnyShape ((e.restrictionFunctor C).mapArrow.map a) := by
  let a' : Arrow.mk φ.hom ⟶ Arrow.mk ψ.hom :=
    Arrow.homMk' a.left a.right (w := a.w)
  let ae : Arrow.mk (HomologicalComplex.restrictionMap φ.hom e) ⟶
      Arrow.mk (HomologicalComplex.restrictionMap ψ.hom e) :=
    Arrow.homMk' (HomologicalComplex.restrictionMap a.left e)
      (HomologicalComplex.restrictionMap a.right e) (w := by
        ext i
        exact congrArg (fun f => f.f (e.f i)) a.w)
  ext i
  change (HomologicalComplex.restrictionMap (mapArrowHomAnyShape a') e).f i ≫
      (restrictionIso ψ.hom e).hom.f i =
    (restrictionIso φ.hom e).hom.f i ≫ (mapArrowHomAnyShape ae).f i
  apply (cancel_epi ((homotopyCofiber φ.hom).restrictionXIso e rfl).inv).1
  by_cases hi : c.Rel i (c.next i)
  · apply ext_from_X φ.hom (e.f (c.next i)) (e.f i) (e.rel hi)
    · rw [HomologicalComplex.restrictionMap_f' (mapArrowHomAnyShape a') e rfl]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [inlX_mapArrowHomAnyShape_assoc,
        inlX_restrictionIso_hom_f ψ.hom e (c.next i) i hi,
        inlX_restrictionIso_hom_f_assoc φ.hom e (c.next i) i hi,
        inlX_mapArrowHomAnyShape ae (c.next i) i hi]
      simp [a', ae, HomologicalComplex.restriction, HomologicalComplex.restrictionMap]
    · rw [HomologicalComplex.restrictionMap_f' (mapArrowHomAnyShape a') e rfl]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [inrX_mapArrowHomAnyShape_assoc, inrX_restrictionIso_hom_f ψ.hom e i,
        inrX_restrictionIso_hom_f_assoc φ.hom e i, inrX_mapArrowHomAnyShape ae i]
      simp [a', ae, HomologicalComplex.restriction, HomologicalComplex.restrictionMap]
  · apply ext_from_X' φ.hom (e.f i) (not_rel_next_of_not_rel_next e i hi)
    rw [HomologicalComplex.restrictionMap_f' (mapArrowHomAnyShape a') e rfl]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [inrX_mapArrowHomAnyShape_assoc, inrX_restrictionIso_hom_f ψ.hom e i,
      inrX_restrictionIso_hom_f_assoc φ.hom e i, inrX_mapArrowHomAnyShape ae i]
    simp [a', ae, HomologicalComplex.restriction, HomologicalComplex.restrictionMap]

/-- Restriction commutes naturally with the arbitrary-shape cofiber functor
through the original canonical restriction isomorphism. -/
def restrictionNatIsoAnyShape :
    homotopyCofiberFunctorAnyShape (C := C) (c := c') ⋙ e.restrictionFunctor C ≅
      (e.restrictionFunctor C).mapArrow ⋙ homotopyCofiberFunctorAnyShape :=
  NatIso.ofComponents (fun φ => restrictionIso φ.hom e)
    (fun a => restrictionIso_naturality_anyShape e a)

@[simp]
theorem restrictionNatIsoAnyShape_hom_app (φ : Arrow (HomologicalComplex C c')) :
    (restrictionNatIsoAnyShape (C := C) e).hom.app φ = (restrictionIso φ.hom e).hom := rfl

@[simp]
theorem restrictionNatIsoAnyShape_inv_app (φ : Arrow (HomologicalComplex C c')) :
    (restrictionNatIsoAnyShape (C := C) e).inv.app φ = (restrictionIso φ.hom e).inv := rfl

end HomologicalComplex.homotopyCofiber
