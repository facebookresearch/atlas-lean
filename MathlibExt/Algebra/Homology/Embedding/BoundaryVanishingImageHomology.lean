/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Embedding.BoundaryVanishingComparison
public import MathlibExt.Algebra.Homology.Embedding.BoundaryVanishingCycles
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-!
# Image-degree homology of actual boundary-vanishing comparisons

The global native-component inclusion induces the local outgoing homology
comparison after the native homology-of-extension isomorphism. The incoming
native lift induces the reverse local comparison. An additional local
vanishing condition on the other side makes the selected homology map an
isomorphism; no condition is placed on cohomology outside the image.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w w'

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
  {I : Type w} {J : Type w'} {c : ComplexShape I} {d : ComplexShape J}
  (K : HomologicalComplex C d) (e : c.Embedding d) [e.IsRelIff] (j : I)
  [K.HasHomology (e.f j)] [(K.restriction e).HasHomology j]
  [(K.stupidTrunc e).HasHomology (e.f j)]

/-- The native homology-of-extension isomorphism followed by the actual
local restriction homology comparison. -/
def stupidTruncHomologyIsoOfBoundaryVanishing
    (hout : e.BoundaryLE j → K.d (e.f j) (d.next (e.f j)) = 0)
    (hin : e.BoundaryGE j → K.d (d.prev (e.f j)) (e.f j) = 0) :
    (K.stupidTrunc e).homology (e.f j) ≅ K.homology (e.f j) :=
  (K.restriction e).extendHomologyIso e rfl ≪≫
    restrictionHomologyIsoOfBoundaryVanishing K e j hout hin

/-- The actual outgoing inclusion induces exactly the local native
short-complex homology comparison in every selected image degree. -/
theorem homologyMap_ιStupidTruncOfBoundaryVanishing
    (hout : ∀ i, e.BoundaryLE i → K.d (e.f i) (d.next (e.f i)) = 0) :
    homologyMap (ιStupidTruncOfBoundaryVanishing K e hout) (e.f j) =
      ((K.restriction e).extendHomologyIso e rfl).hom ≫
        restrictionHomologyMapOfBoundaryVanishing K e j (hout j) := by
  have hh := ShortComplex.π_homologyMap_ι
    ((shortComplexFunctor C d (e.f j)).map (ιStupidTruncOfBoundaryVanishing K e hout))
  change (K.stupidTrunc e).homologyπ (e.f j) ≫
        homologyMap (ιStupidTruncOfBoundaryVanishing K e hout) (e.f j) ≫ K.homologyι (e.f j) =
      (K.stupidTrunc e).iCycles (e.f j) ≫
        (ιStupidTruncOfBoundaryVanishing K e hout).f (e.f j) ≫ K.pOpcycles (e.f j) at hh
  apply (cancel_epi ((K.stupidTrunc e).homologyπ (e.f j))).1
  apply (cancel_mono (K.homologyι (e.f j))).1
  simp only [Category.assoc]
  rw [hh, homologyπ_extendHomologyIso_hom_assoc (K.restriction e) e rfl,
    π_restrictionHomologyMapOfBoundaryVanishing_ι K e j (hout j),
    extendCyclesIso_hom_iCycles_assoc (K.restriction e) e rfl,
    ιStupidTruncOfBoundaryVanishing_f_image]
  simp [stupidTruncXIso_rfl, restrictionXIso, Category.assoc]

/-- The actual incoming native lift induces the reverse local homology
comparison, followed by inverse native homology of extension. -/
theorem homologyMap_πStupidTruncOfBoundaryVanishing
    (hin : ∀ i, e.BoundaryGE i → K.d (d.prev (e.f i)) (e.f i) = 0) :
    restrictionHomologyInvOfBoundaryVanishing K e j (hin j) ≫
        ((K.restriction e).extendHomologyIso e rfl).inv =
      homologyMap (πStupidTruncOfBoundaryVanishing K e hin) (e.f j) := by
  have hh := ShortComplex.π_homologyMap_ι
    ((shortComplexFunctor C d (e.f j)).map (πStupidTruncOfBoundaryVanishing K e hin))
  change K.homologyπ (e.f j) ≫
        homologyMap (πStupidTruncOfBoundaryVanishing K e hin) (e.f j) ≫
        (K.stupidTrunc e).homologyι (e.f j) =
      K.iCycles (e.f j) ≫ (πStupidTruncOfBoundaryVanishing K e hin).f (e.f j) ≫
        (K.stupidTrunc e).pOpcycles (e.f j) at hh
  apply (cancel_epi (K.homologyπ (e.f j))).1
  apply (cancel_mono ((K.stupidTrunc e).homologyι (e.f j))).1
  simp only [Category.assoc]
  rw [hh, extendHomologyIso_inv_homologyι (K.restriction e) e rfl,
    π_restrictionHomologyInvOfBoundaryVanishing_ι_assoc K e j (hin j),
    pOpcycles_extendOpcyclesIso_inv (K.restriction e) e rfl,
    πStupidTruncOfBoundaryVanishing_f_image]
  simp [stupidTruncXIso_rfl, restrictionXIso, Category.assoc]

/-- Outgoing vanishing gives the comparison map; actual incoming vanishing
only at this image degree makes its homology map an isomorphism there. -/
theorem isIso_homologyMap_ιStupidTruncOfBoundaryVanishing
    (hout : ∀ i, e.BoundaryLE i → K.d (e.f i) (d.next (e.f i)) = 0)
    (hin : e.BoundaryGE j → K.d (d.prev (e.f j)) (e.f j) = 0) :
    IsIso (homologyMap (ιStupidTruncOfBoundaryVanishing K e hout) (e.f j)) := by
  rw [homologyMap_ιStupidTruncOfBoundaryVanishing K e j hout]
  exact inferInstanceAs <| IsIso (stupidTruncHomologyIsoOfBoundaryVanishing K e j (hout j) hin).hom

/-- The dual statement requires global incoming vanishing to form the map
and only local outgoing vanishing for this image-degree isomorphism. -/
theorem isIso_homologyMap_πStupidTruncOfBoundaryVanishing
    (hin : ∀ i, e.BoundaryGE i → K.d (d.prev (e.f i)) (e.f i) = 0)
    (hout : e.BoundaryLE j → K.d (e.f j) (d.next (e.f j)) = 0) :
    IsIso (homologyMap (πStupidTruncOfBoundaryVanishing K e hin) (e.f j)) := by
  rw [← homologyMap_πStupidTruncOfBoundaryVanishing K e j hin]
  exact inferInstanceAs <| IsIso (stupidTruncHomologyIsoOfBoundaryVanishing K e j hout (hin j)).inv

end HomologicalComplex
