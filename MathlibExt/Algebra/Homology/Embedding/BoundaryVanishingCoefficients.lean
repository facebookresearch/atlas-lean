/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Embedding.BoundaryVanishingQuasiIso
public import MathlibExt.Algebra.Homology.Embedding.MapExtend

/-!
# Additive coefficient transport of boundary-vanishing comparisons

An additive functor preserves the zero crossing differentials. The
zero-extension coefficient isomorphism identifies the inclusion and
projection of the mapped complex with the maps of the original comparisons.

When the coefficient functor also preserves homology, outside-homology
vanishing gives quasi-isomorphisms after coefficient change.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD w w'

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  (F : C ⥤ D) [F.Additive]
  {I : Type w} {J : Type w'} {c : ComplexShape I} {d : ComplexShape J}
  (K : HomologicalComplex C d) (e : c.Embedding d) [e.IsRelIff]

theorem outgoingBoundaryVanishing_map
    (hout : ∀ i, e.BoundaryLE i → K.d (e.f i) (d.next (e.f i)) = 0) :
    ∀ i, e.BoundaryLE i →
      ((F.mapHomologicalComplex d).obj K).d (e.f i) (d.next (e.f i)) = 0 := by
  intro i hi
  change F.map (K.d (e.f i) (d.next (e.f i))) = 0
  rw [hout i hi, F.map_zero]

theorem incomingBoundaryVanishing_map
    (hin : ∀ i, e.BoundaryGE i → K.d (d.prev (e.f i)) (e.f i) = 0) :
    ∀ i, e.BoundaryGE i →
      ((F.mapHomologicalComplex d).obj K).d (d.prev (e.f i)) (e.f i) = 0 := by
  intro i hi
  change F.map (K.d (d.prev (e.f i)) (e.f i)) = 0
  rw [hin i hi, F.map_zero]

/-- Coefficient change commutes with extending the restriction by zero. -/
def boundaryVanishingCoefficientIso :
    ((F.mapHomologicalComplex d).obj K).stupidTrunc e ≅
      (F.mapHomologicalComplex d).obj (K.stupidTrunc e) := by
  change ((F.mapHomologicalComplex c).obj (K.restriction e)).extend e ≅
    (F.mapHomologicalComplex d).obj ((K.restriction e).extend e)
  exact (F.mapHomologicalComplexExtendIso e).app (K.restriction e)

@[reassoc]
theorem boundaryVanishingCoefficientIso_hom_f_image (i : I) :
    (boundaryVanishingCoefficientIso F K e).hom.f (e.f i) ≫
        F.map (K.stupidTruncXIso e (i := i) rfl).hom =
      (((F.mapHomologicalComplex d).obj K).stupidTruncXIso e (i := i) rfl).hom := by
  change ((F.mapHomologicalComplexExtendIso e).hom.app (K.restriction e)).f (e.f i) ≫
      F.map (K.stupidTruncXIso e (i := i) rfl).hom =
    (((F.mapHomologicalComplex d).obj K).stupidTruncXIso e (i := i) rfl).hom
  simpa only [stupidTruncXIso_rfl] using
    F.mapHomologicalComplexExtendIso_hom_app_f e (K.restriction e) i (e.f i) rfl

/-- The inclusion commutes with additive coefficient change through the
zero-extension coefficient isomorphism. -/
@[reassoc]
theorem boundaryVanishingCoefficientIso_ι
    (hout : ∀ i, e.BoundaryLE i → K.d (e.f i) (d.next (e.f i)) = 0) :
    (boundaryVanishingCoefficientIso F K e).hom ≫
        (F.mapHomologicalComplex d).map (ιStupidTruncOfBoundaryVanishing K e hout) =
      ιStupidTruncOfBoundaryVanishing ((F.mapHomologicalComplex d).obj K) e
        (outgoingBoundaryVanishing_map F K e hout) := by
  classical
  ext j
  by_cases hj : ∃ i, e.f i = j
  · obtain ⟨i, rfl⟩ := hj
    simp only [comp_f, Functor.mapHomologicalComplex_map_f,
      ιStupidTruncOfBoundaryVanishing_f_image]
    exact boundaryVanishingCoefficientIso_hom_f_image F K e i
  · exact (((F.mapHomologicalComplex d).obj K).isZero_stupidTrunc_X e j
      (by simpa only [not_exists] using hj)).eq_of_src _ _

/-- The projection commutes with additive coefficient change through the
same zero-extension coefficient isomorphism. -/
@[reassoc]
theorem boundaryVanishingCoefficientIso_π
    (hin : ∀ i, e.BoundaryGE i → K.d (d.prev (e.f i)) (e.f i) = 0) :
    (F.mapHomologicalComplex d).map (πStupidTruncOfBoundaryVanishing K e hin) =
      πStupidTruncOfBoundaryVanishing ((F.mapHomologicalComplex d).obj K) e
          (incomingBoundaryVanishing_map F K e hin) ≫
        (boundaryVanishingCoefficientIso F K e).hom := by
  classical
  ext j
  by_cases hj : ∃ i, e.f i = j
  · obtain ⟨i, rfl⟩ := hj
    simp only [comp_f, Functor.mapHomologicalComplex_map_f,
      πStupidTruncOfBoundaryVanishing_f_image]
    apply (cancel_mono (F.map (K.stupidTruncXIso e (i := i) rfl).hom)).1
    rw [Category.assoc, boundaryVanishingCoefficientIso_hom_f_image,
      ← F.map_comp, Iso.inv_hom_id, F.map_id, Iso.inv_hom_id]
  · have hz : IsZero (((F.mapHomologicalComplex d).obj (K.stupidTrunc e)).X j) :=
      F.map_isZero (K.isZero_stupidTrunc_X e j (by simpa only [not_exists] using hj))
    exact hz.eq_of_tgt _ _

section Homology

variable [CategoryWithHomology C] [CategoryWithHomology D] [hF : F.PreservesHomology]

include hF

theorem quasiIso_ιStupidTruncOfBoundaryVanishing_map
    (hout : ∀ i, e.BoundaryLE i → K.d (e.f i) (d.next (e.f i)) = 0)
    (hin : ∀ i, e.BoundaryGE i → K.d (d.prev (e.f i)) (e.f i) = 0)
    (houtside : ∀ j, (∀ i, e.f i ≠ j) → IsZero (K.homology j)) :
    QuasiIso (ιStupidTruncOfBoundaryVanishing ((F.mapHomologicalComplex d).obj K) e
      (outgoingBoundaryVanishing_map F K e hout)) := by
  haveI : QuasiIso (ιStupidTruncOfBoundaryVanishing K e hout) :=
    (quasiIso_ιStupidTruncOfBoundaryVanishing_iff K e hout hin).2 houtside
  rw [← boundaryVanishingCoefficientIso_ι F K e hout]
  infer_instance

theorem quasiIso_πStupidTruncOfBoundaryVanishing_map
    (hout : ∀ i, e.BoundaryLE i → K.d (e.f i) (d.next (e.f i)) = 0)
    (hin : ∀ i, e.BoundaryGE i → K.d (d.prev (e.f i)) (e.f i) = 0)
    (houtside : ∀ j, (∀ i, e.f i ≠ j) → IsZero (K.homology j)) :
    QuasiIso (πStupidTruncOfBoundaryVanishing ((F.mapHomologicalComplex d).obj K) e
      (incomingBoundaryVanishing_map F K e hin)) := by
  haveI : QuasiIso (πStupidTruncOfBoundaryVanishing K e hin) :=
    (quasiIso_πStupidTruncOfBoundaryVanishing_iff K e hout hin).2 houtside
  haveI : QuasiIso
      (πStupidTruncOfBoundaryVanishing ((F.mapHomologicalComplex d).obj K) e
          (incomingBoundaryVanishing_map F K e hin) ≫
        (boundaryVanishingCoefficientIso F K e).hom) := by
    rw [← boundaryVanishingCoefficientIso_π F K e hin]
    infer_instance
  exact quasiIso_of_comp_right
    (πStupidTruncOfBoundaryVanishing ((F.mapHomologicalComplex d).obj K) e
      (incomingBoundaryVanishing_map F K e hin)) (boundaryVanishingCoefficientIso F K e).hom

end Homology

end HomologicalComplex
