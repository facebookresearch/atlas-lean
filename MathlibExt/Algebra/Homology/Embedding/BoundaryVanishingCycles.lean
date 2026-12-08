/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Embedding.BoundaryVanishingHomology
public import MathlibExt.Algebra.Homology.Embedding.RestrictionHomology

/-!
# Native cycles and opcycles under actual boundary vanishing

At a nonboundary degree the existing neighbor-compatible restriction
isomorphisms apply. At a boundary, the actual zero differential identifies
cycles or opcycles with the middle object by the native kernel or cokernel
isomorphism. These local comparisons use no global geometric closure.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w w'

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {I : Type w} {J : Type w'} {c : ComplexShape I} {d : ComplexShape J}
  (K : HomologicalComplex C d) (e : c.Embedding d) [e.IsRelIff] (j : I)
  [K.HasHomology (e.f j)] [(K.restriction e).HasHomology j]

/-- The cycles comparison at an image degree uses the native comparison
when the successor is represented, or the two native zero-differential
kernel isomorphisms when the outgoing edge crosses the image. -/
def restrictionCyclesIsoOfBoundaryVanishing
    (hout : e.BoundaryLE j → K.d (e.f j) (d.next (e.f j)) = 0) :
    (K.restriction e).cycles j ≅ K.cycles (e.f j) := by
  classical
  exact if hb : e.BoundaryLE j then
    (K.restriction e).iCyclesIso j (c.next j) rfl
        (restriction_d_next_eq_zero_of_boundaryLE K e j hb) ≪≫
      K.restrictionXIso e rfl ≪≫
      (K.iCyclesIso (e.f j) (d.next (e.f j)) rfl (hout hb)).symm
  else K.restrictionCyclesIsoAt e j (e.next_f_of_not_boundaryLE rfl hb)

/-- The opcycles comparison is the dual native cokernel comparison at
an actual vanishing incoming boundary differential. -/
def restrictionOpcyclesIsoOfBoundaryVanishing
    (hin : e.BoundaryGE j → K.d (d.prev (e.f j)) (e.f j) = 0) :
    (K.restriction e).opcycles j ≅ K.opcycles (e.f j) := by
  classical
  exact if hb : e.BoundaryGE j then
    ((K.restriction e).pOpcyclesIso (c.prev j) j rfl
        (restriction_d_prev_eq_zero_of_boundaryGE K e j hb)).symm ≪≫
      K.restrictionXIso e rfl ≪≫
      K.pOpcyclesIso (d.prev (e.f j)) (e.f j) rfl (hin hb)
  else K.restrictionOpcyclesIsoAt e j (e.prev_f_of_not_boundaryGE rfl hb)

@[reassoc (attr := simp)]
theorem restrictionCyclesIsoOfBoundaryVanishing_hom_iCycles
    (hout : e.BoundaryLE j → K.d (e.f j) (d.next (e.f j)) = 0) :
    (restrictionCyclesIsoOfBoundaryVanishing K e j hout).hom ≫ K.iCycles (e.f j) =
      (K.restriction e).iCycles j ≫ (K.restrictionXIso e rfl).hom := by
  classical
  by_cases hb : e.BoundaryLE j
  · simp [restrictionCyclesIsoOfBoundaryVanishing, hb, Category.assoc]
  · simp only [restrictionCyclesIsoOfBoundaryVanishing, dif_neg hb]
    exact K.restrictionCyclesIsoAt_hom_iCycles e j (e.next_f_of_not_boundaryLE rfl hb)

@[reassoc (attr := simp)]
theorem pOpcycles_restrictionOpcyclesIsoOfBoundaryVanishing_hom
    (hin : e.BoundaryGE j → K.d (d.prev (e.f j)) (e.f j) = 0) :
    (K.restriction e).pOpcycles j ≫ (restrictionOpcyclesIsoOfBoundaryVanishing K e j hin).hom =
      (K.restrictionXIso e rfl).hom ≫ K.pOpcycles (e.f j) := by
  classical
  by_cases hb : e.BoundaryGE j
  · simp [restrictionOpcyclesIsoOfBoundaryVanishing, hb, Category.assoc]
  · simp only [restrictionOpcyclesIsoOfBoundaryVanishing, dif_neg hb]
    exact K.pOpcycles_restrictionOpcyclesIsoAt_hom e j (e.prev_f_of_not_boundaryGE rfl hb)

@[reassoc (attr := simp)]
theorem pOpcycles_restrictionOpcyclesIsoOfBoundaryVanishing_inv
    (hin : e.BoundaryGE j → K.d (d.prev (e.f j)) (e.f j) = 0) :
    K.pOpcycles (e.f j) ≫ (restrictionOpcyclesIsoOfBoundaryVanishing K e j hin).inv =
      (K.restrictionXIso e rfl).inv ≫ (K.restriction e).pOpcycles j := by
  apply (cancel_mono (restrictionOpcyclesIsoOfBoundaryVanishing K e j hin).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    pOpcycles_restrictionOpcyclesIsoOfBoundaryVanishing_hom, Iso.inv_hom_id_assoc]

/-- The local forward homology map uses the native cycles comparison and
the native homology projection. -/
@[reassoc (attr := simp)]
theorem homologyπ_restrictionHomologyMapOfBoundaryVanishing
    (hout : e.BoundaryLE j → K.d (e.f j) (d.next (e.f j)) = 0) :
    (K.restriction e).homologyπ j ≫ restrictionHomologyMapOfBoundaryVanishing K e j hout =
      (restrictionCyclesIsoOfBoundaryVanishing K e j hout).hom ≫ K.homologyπ (e.f j) := by
  have hc : ShortComplex.cyclesMap (boundaryRestrictionSCMapOut K e j hout) =
      (restrictionCyclesIsoOfBoundaryVanishing K e j hout).hom := by
    apply (cancel_mono (K.iCycles (e.f j))).1
    rw [ShortComplex.cyclesMap_i, restrictionCyclesIsoOfBoundaryVanishing_hom_iCycles]
    rfl
  have hh := ShortComplex.homologyπ_naturality (boundaryRestrictionSCMapOut K e j hout)
  rw [hc] at hh
  exact hh

/-- The incoming local homology map uses the inverse native opcycles
comparison and the native homology inclusion. -/
@[reassoc (attr := simp)]
theorem restrictionHomologyInvOfBoundaryVanishing_homologyι
    (hin : e.BoundaryGE j → K.d (d.prev (e.f j)) (e.f j) = 0) :
    restrictionHomologyInvOfBoundaryVanishing K e j hin ≫ (K.restriction e).homologyι j =
      K.homologyι (e.f j) ≫ (restrictionOpcyclesIsoOfBoundaryVanishing K e j hin).inv := by
  have hc : ShortComplex.opcyclesMap (boundaryRestrictionSCMapIn K e j hin) =
      (restrictionOpcyclesIsoOfBoundaryVanishing K e j hin).inv := by
    apply (cancel_epi (K.pOpcycles (e.f j))).1
    rw [ShortComplex.p_opcyclesMap, pOpcycles_restrictionOpcyclesIsoOfBoundaryVanishing_inv]
    rfl
  have hh := ShortComplex.homologyι_naturality (boundaryRestrictionSCMapIn K e j hin)
  rw [hc] at hh
  exact hh

end HomologicalComplex
