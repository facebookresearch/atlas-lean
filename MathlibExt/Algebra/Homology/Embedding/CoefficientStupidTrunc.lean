/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Embedding.StupidTrunc

/-!
# Coefficients and an included stupid truncation

A functor preserving zero morphisms commutes with stupid truncation along
an embedding admitting its native inclusion. On retained degrees the
comparison uses the actual truncation charts. Outside the image it is the
unique isomorphism between zero objects. No additivity, exactness, or
preservation of products or coproducts is required for this comparison.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uA vA uB vB w w'

namespace HomologicalComplex

variable {A : Type uA} [Category.{vA} A] [HasZeroMorphisms A] [HasZeroObject A]
  {B : Type uB} [Category.{vB} B] [HasZeroMorphisms B] [HasZeroObject B]
  (Φ : A ⥤ B) [Φ.PreservesZeroMorphisms]
  {I : Type w} {I' : Type w'} {c : ComplexShape I} {c' : ComplexShape I'}
  (e : c.Embedding c')
  (K : HomologicalComplex A c')

section RetainedDegrees

variable [e.IsRelIff]

/-- The coefficient comparison in one degree of a stupid truncation. -/
def coefficientStupidTruncXIso (i : I') :
    Φ.obj ((K.stupidTrunc e).X i) ≅
      (((Φ.mapHomologicalComplex c').obj K).stupidTrunc e).X i := by
  classical
  exact if hi : ∃ p, e.f p = i then
    Φ.mapIso (K.stupidTruncXIso e hi.choose_spec) ≪≫
      (((Φ.mapHomologicalComplex c').obj K).stupidTruncXIso e hi.choose_spec).symm
  else
    (Φ.map_isZero (K.isZero_stupidTrunc_X e i
      (fun p hp => hi ⟨p, hp⟩))).isoZero ≪≫
      (((Φ.mapHomologicalComplex c').obj K).isZero_stupidTrunc_X e i
        (fun p hp => hi ⟨p, hp⟩)).isoZero.symm

/-- At a retained degree the coefficient comparison is conjugation by the
two actual truncation charts. -/
theorem coefficientStupidTruncXIso_of_mem {p : I} {i : I'} (hi : e.f p = i) :
    coefficientStupidTruncXIso Φ e K i =
      Φ.mapIso (K.stupidTruncXIso e hi) ≪≫
        (((Φ.mapHomologicalComplex c').obj K).stupidTruncXIso e hi).symm := by
  classical
  have hmem : ∃ p, e.f p = i := ⟨p, hi⟩
  rw [coefficientStupidTruncXIso, dite_eq_left hmem]
  rw [K.congr_stupidTruncXIso e hmem.choose_spec hi,
    ((Φ.mapHomologicalComplex c').obj K).congr_stupidTruncXIso e hmem.choose_spec hi]

end RetainedDegrees

section IncludedTruncation

variable [e.IsTruncGE]

/-- The native inclusion component is the retained-degree chart. -/
theorem ιStupidTrunc_f_eq_chart {p : I} {i : I'} (hi : e.f p = i) :
    (K.ιStupidTrunc e).f i = (K.stupidTruncXIso e hi).hom := by
  change K.ιStupidTruncf e i = _
  simpa only [stupidTruncXIso, restrictionXIso, Iso.trans_hom] using
    K.ιStupidTruncf'_eq e hi

/-- The coefficient comparison preserves the original truncation inclusion. -/
@[reassoc (attr := simp)]
theorem coefficientStupidTruncXIso_hom_ι (i : I') :
    (coefficientStupidTruncXIso Φ e K i).hom ≫
        (((Φ.mapHomologicalComplex c').obj K).ιStupidTrunc e).f i =
      Φ.map ((K.ιStupidTrunc e).f i) := by
  classical
  by_cases hi : ∃ p, e.f p = i
  · obtain ⟨p, hp⟩ := hi
    rw [coefficientStupidTruncXIso_of_mem Φ e K hp,
      ιStupidTrunc_f_eq_chart e ((Φ.mapHomologicalComplex c').obj K) hp,
      ιStupidTrunc_f_eq_chart e K hp]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · exact (Φ.map_isZero (K.isZero_stupidTrunc_X e i
      (fun p hp => hi ⟨p, hp⟩))).eq_of_src _ _

/-- Applying coefficients before or after an included stupid truncation
gives isomorphic complexes, with their actual differential and inclusion. -/
def coefficientStupidTruncIso :
    (Φ.mapHomologicalComplex c').obj (K.stupidTrunc e) ≅
      ((Φ.mapHomologicalComplex c').obj K).stupidTrunc e :=
  Hom.isoOfComponents (coefficientStupidTruncXIso Φ e K) (by
    intro i j _
    apply (cancel_mono
      ((((Φ.mapHomologicalComplex c').obj K).ιStupidTrunc e).f j)).1
    change ((coefficientStupidTruncXIso Φ e K i).hom ≫
        (((Φ.mapHomologicalComplex c').obj K).stupidTrunc e).d i j) ≫
          (((Φ.mapHomologicalComplex c').obj K).ιStupidTrunc e).f j =
      (Φ.map ((K.stupidTrunc e).d i j) ≫
        (coefficientStupidTruncXIso Φ e K j).hom) ≫
          (((Φ.mapHomologicalComplex c').obj K).ιStupidTrunc e).f j
    calc
      _ = (coefficientStupidTruncXIso Φ e K i).hom ≫
          ((((Φ.mapHomologicalComplex c').obj K).ιStupidTrunc e).f i ≫
            Φ.map (K.d i j)) := by
        have hd : ((Φ.mapHomologicalComplex c').obj K).d i j = Φ.map (K.d i j) := rfl
        rw [Category.assoc,
          ← (((Φ.mapHomologicalComplex c').obj K).ιStupidTrunc e).comm i j, hd]
      _ = Φ.map ((K.ιStupidTrunc e).f i) ≫ Φ.map (K.d i j) := by
        rw [← Category.assoc, coefficientStupidTruncXIso_hom_ι]
      _ = Φ.map ((K.stupidTrunc e).d i j) ≫ Φ.map ((K.ιStupidTrunc e).f j) := by
        rw [← Φ.map_comp, (K.ιStupidTrunc e).comm, Φ.map_comp]
      _ = _ := by rw [Category.assoc, coefficientStupidTruncXIso_hom_ι])

/-- Naturality in the original inclusion is part of the comparison, rather
than an extra property of an arbitrary isomorphism. -/
@[reassoc (attr := simp)]
theorem coefficientStupidTruncIso_hom_ι :
    (coefficientStupidTruncIso Φ e K).hom ≫
        ((Φ.mapHomologicalComplex c').obj K).ιStupidTrunc e =
      (Φ.mapHomologicalComplex c').map (K.ιStupidTrunc e) := by
  ext i
  exact coefficientStupidTruncXIso_hom_ι Φ e K i

/-- The inverse retained-degree comparison preserves the inverse chart. -/
@[reassoc (attr := simp)]
theorem coefficientStupidTruncIso_inv_chart {p : I} {i : I'} (hi : e.f p = i) :
    (((Φ.mapHomologicalComplex c').obj K).stupidTruncXIso e hi).inv ≫
        (coefficientStupidTruncIso Φ e K).inv.f i =
      Φ.map ((K.stupidTruncXIso e hi).inv) := by
  change (((Φ.mapHomologicalComplex c').obj K).stupidTruncXIso e hi).inv ≫
      (coefficientStupidTruncXIso Φ e K i).inv = _
  rw [coefficientStupidTruncXIso_of_mem Φ e K hi]
  simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

variable {K} {L : HomologicalComplex A c'}

/-- The included-truncation comparison is natural in a complex morphism. -/
@[reassoc]
theorem coefficientStupidTruncIso_naturality (f : K ⟶ L) :
    (Φ.mapHomologicalComplex c').map (stupidTruncMap f e) ≫
        (coefficientStupidTruncIso Φ e L).hom =
      (coefficientStupidTruncIso Φ e K).hom ≫
        stupidTruncMap ((Φ.mapHomologicalComplex c').map f) e := by
  apply (cancel_mono (((Φ.mapHomologicalComplex c').obj L).ιStupidTrunc e)).1
  rw [Category.assoc, coefficientStupidTruncIso_hom_ι,
    ← (Φ.mapHomologicalComplex c').map_comp, ιStupidTrunc_naturality,
    (Φ.mapHomologicalComplex c').map_comp]
  rw [Category.assoc, ιStupidTrunc_naturality,
    ← Category.assoc, coefficientStupidTruncIso_hom_ι]

/-- Functorial coefficient comparison for an included stupid truncation. -/
def coefficientStupidTruncNatIso :
    e.stupidTruncFunctor A ⋙ Φ.mapHomologicalComplex c' ≅
      Φ.mapHomologicalComplex c' ⋙ e.stupidTruncFunctor B :=
  NatIso.ofComponents (fun K => coefficientStupidTruncIso Φ e K)
    (fun f => coefficientStupidTruncIso_naturality Φ e f)

end IncludedTruncation

end HomologicalComplex
