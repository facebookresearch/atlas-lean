/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.MapFunctorOppositeDiagram

/-!
# Composition of opposite coefficient comparisons

Let `T : C ⥤ D` and `U : D ⥤ E` be additive functors preserving finite
limits and colimits between abelian categories. The opposite comparison for
their composite agrees with the two successive opposite comparisons through
the canonical full spectral-sequence composition isomorphisms.

The same equation compares the original spectral-object opposite chart with
successive coefficient transport. It holds over any supported diagram and
retains the page shape, initial page and successor-homology maps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uE vE uP uJ vJ

/-- An additive functor preserving finite limits and colimits between abelian
categories preserves the homology of every short complex. -/
local instance compositionTarget_preservesHomology
    {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
    (V : A ⥤ B) [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V] :
    V.PreservesHomology :=
  ((Functor.exact_tfae V).out 4 3).mp ⟨inferInstance, inferInstance⟩

/-- The opposite of a finite-exact functor preserves finite limits. -/
local instance compositionTargetOp_preservesFiniteLimits
    {A B : Type*} [Category* A] [Category* B]
    (V : A ⥤ B) [PreservesFiniteColimits V] : PreservesFiniteLimits V.op :=
  preservesFiniteLimits_op V

/-- The opposite of a finite-exact functor preserves finite colimits. -/
local instance compositionTargetOp_preservesFiniteColimits
    {A B : Type*} [Category* A] [Category* B]
    (V : A ⥤ B) [PreservesFiniteLimits V] : PreservesFiniteColimits V.op :=
  preservesFiniteColimits_op V

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {P : Type uP} {c : ℤ → ComplexShape P} {r₀ : ℤ}
  (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  (U : D ⥤ E) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]

/-- The composite opposite comparison agrees with the successive comparisons
for `T` and `U`. The forward composition comparison on the original sequence
occurs with reversed direction after taking opposites. -/
theorem mapSpectralSequenceOpIso_comp_hom (X : SpectralSequence C c r₀) :
    ((mapSpectralSequenceCompIso T.op U.op X.op).hom ≫
        (mapSpectralSequenceOpIso (T ⋙ U) X).hom) ≫
          SpectralSequence.opMap (mapSpectralSequenceCompIso T U X).hom =
      U.op.mapSpectralSequenceHom (mapSpectralSequenceOpIso T X).hom ≫
        (mapSpectralSequenceOpIso U (T.mapSpectralSequence X)).hom := by
  apply SpectralSequence.hom_ext
  intro r hr
  apply HomologicalComplex.Hom.ext
  funext p
  change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = U.op.map (𝟙 _) ≫ 𝟙 _
  simp only [Functor.map_id, Category.id_comp]

/-- The inverse composite opposite comparison agrees with the inverse
successive comparisons, in the order dictated by the reversed full maps. -/
theorem mapSpectralSequenceOpIso_comp_inv (X : SpectralSequence C c r₀) :
    (SpectralSequence.opMap (mapSpectralSequenceCompIso T U X).inv ≫
        (mapSpectralSequenceOpIso (T ⋙ U) X).inv) ≫
          (mapSpectralSequenceCompIso T.op U.op X.op).inv =
      (mapSpectralSequenceOpIso U (T.mapSpectralSequence X)).inv ≫
        U.op.mapSpectralSequenceHom (mapSpectralSequenceOpIso T X).inv := by
  apply SpectralSequence.hom_ext
  intro r hr
  apply HomologicalComplex.Hom.ext
  funext p
  change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ U.op.map (𝟙 _)
  simp only [Functor.map_id, Category.id_comp]

end CategoryTheory.Functor

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {I : Type*} [Preorder I] {P : Type uP}
  {c : ℤ → ComplexShape P} {r₀ : ℤ}
  {J : Type uJ} [Category.{vJ} J]
  (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  (U : D ⥤ E) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]

/-- Exact coefficient transport preserves the support of each original
spectral object in a diagram, with the same recipe and initial page. -/
local instance compositionDiagram_mappedSupport
    (data : SpectralSequenceDataCore I c r₀)
    (F : J ⥤ SpectralObject C I) [∀ j, (F.obj j).HasSpectralSequence data] :
    ∀ j, ((F ⋙ T.spectralObjectFunctor).obj j).HasSpectralSequence data :=
  fun j => by
    change (T.mapSpectralObject (F.obj j)).HasSpectralSequence data
    infer_instance

/-- Reversing a supported diagram preserves the reversed recipe and the
original initial page. -/
local instance compositionDiagram_opSupport
    (data : SpectralSequenceDataCore I c r₀)
    (F : J ⥤ SpectralObject C I) [∀ j, (F.obj j).HasSpectralSequence data] :
    ∀ j, ((F.op ⋙ opFunctor (C := C) (I := I)).obj j).HasSpectralSequence data.op :=
  fun j => by
    change (F.obj (Opposite.unop j)).op.HasSpectralSequence data.op
    infer_instance

/-- The original opposite chart followed by the successive comparisons for
`T` and `U` agrees with the full spectral-object chart for `T ⋙ U`, after
inserting the canonical composition comparisons at its two ends. -/
theorem mapSpectralObject_opFullChart_comp
    (data : SpectralSequenceDataCore I c r₀)
    (X : SpectralObject C I) [X.HasSpectralSequence data] :
    (U.op.mapSpectralSequenceHom
        (T.op.mapSpectralSequenceHom (opSpectralSequenceIso data X).hom) ≫
      U.op.mapSpectralSequenceHom
        (Functor.mapSpectralSequenceOpIso T (X.spectralSequence data)).hom) ≫
      (Functor.mapSpectralSequenceOpIso U (T.mapSpectralSequence
        (X.spectralSequence data))).hom =
    ((Functor.mapSpectralSequenceCompIso T.op U.op (X.op.spectralSequence data.op)).hom ≫
        ((((T ⋙ U).op.mapSpectralObjectSpectralSequenceIso X.op data.op).hom ≫
          (opSpectralSequenceIso data ((T ⋙ U).mapSpectralObject X)).hom) ≫
            SpectralSequence.opMap
              ((T ⋙ U).mapSpectralObjectSpectralSequenceIso X data).hom)) ≫
      SpectralSequence.opMap
        (Functor.mapSpectralSequenceCompIso T U (X.spectralSequence data)).hom := by
  rw [mapSpectralObject_opFullChart (T ⋙ U) data X]
  let f := (opSpectralSequenceIso data X).hom
  let S := X.spectralSequence data
  let b := U.op.mapSpectralSequenceHom (T.op.mapSpectralSequenceHom f)
  let a := (Functor.mapSpectralSequenceCompIso T.op U.op
    (X.op.spectralSequence data.op)).hom
  let a' := (Functor.mapSpectralSequenceCompIso T.op U.op S.op).hom
  let k := (Functor.mapSpectralSequenceOpIso (T ⋙ U) S).hom
  let q := SpectralSequence.opMap (Functor.mapSpectralSequenceCompIso T U S).hom
  change (b ≫ U.op.mapSpectralSequenceHom
      (Functor.mapSpectralSequenceOpIso T S).hom) ≫
        (Functor.mapSpectralSequenceOpIso U (T.mapSpectralSequence S)).hom =
    (a ≫ ((T ⋙ U).op.mapSpectralSequenceHom f ≫ k)) ≫ q
  calc
    _ = b ≫ (U.op.mapSpectralSequenceHom (Functor.mapSpectralSequenceOpIso T S).hom ≫
        (Functor.mapSpectralSequenceOpIso U (T.mapSpectralSequence S)).hom) :=
      Category.assoc _ _ _
    _ = b ≫ ((a' ≫ k) ≫ q) := by
      rw [← Functor.mapSpectralSequenceOpIso_comp_hom T U S]
    _ = ((b ≫ a') ≫ k) ≫ q := by
      simp only [Category.assoc]
    _ = ((a ≫ (T ⋙ U).op.mapSpectralSequenceHom f) ≫ k) ≫ q := by
      rw [Functor.mapSpectralSequenceCompIso_naturality T.op U.op f]
    _ = (a ≫ ((T ⋙ U).op.mapSpectralSequenceHom f ≫ k)) ≫ q := by
      simp only [Category.assoc]

/-- The full opposite/composite comparison holds over any supported
spectral-object diagram. Native associators retain its original index functor;
both routes use the same full maps and successor-homology equations. -/
theorem coefficientOpSpectralSequenceDiagramIso_fullSquare_comp
    (data : SpectralSequenceDataCore I c r₀)
    (F : J ⥤ SpectralObject C I) [∀ j, (F.obj j).HasSpectralSequence data] :
    (Functor.whiskerRight
        (Functor.whiskerRight (opSpectralSequenceDiagramIso data F).hom
          T.op.mapSpectralSequenceFunctor) U.op.mapSpectralSequenceFunctor ≫
      Functor.whiskerRight
        (Functor.mapSpectralSequenceOpDiagramIso T (spectralSequenceDiagram data F)).hom
          U.op.mapSpectralSequenceFunctor) ≫
      (Functor.mapSpectralSequenceOpDiagramIso U
        (spectralSequenceDiagram data F ⋙ T.mapSpectralSequenceFunctor)).hom =
    ((coefficientCompositeFullDiagramIso T.op U.op
        (spectralSequenceDiagram data.op (F.op ⋙ opFunctor (C := C) (I := I)))).hom ≫
      ((coefficientSpectralSequenceDiagramIso data.op (T ⋙ U).op
          (F.op ⋙ opFunctor (C := C) (I := I))).hom ≫
        (coefficientOpSpectralSequenceDiagramIso data (T ⋙ U) F).hom)) ≫
      Functor.whiskerRight
        (NatTrans.op (coefficientCompositeFullDiagramIso T U
          (spectralSequenceDiagram data F)).hom)
        (SpectralSequence.opFunctor (C := E) (c := c) (r₀ := r₀)) := by
  apply NatTrans.ext
  funext j
  let X := F.obj (Opposite.unop j)
  change (U.op.mapSpectralSequenceHom
        (T.op.mapSpectralSequenceHom (opSpectralSequenceIso data X).hom) ≫
      U.op.mapSpectralSequenceHom
        ((Functor.mapSpectralSequenceOpDiagramIso T (spectralSequenceDiagram data F)).hom.app j)) ≫
      (Functor.mapSpectralSequenceOpDiagramIso U
        (spectralSequenceDiagram data F ⋙ T.mapSpectralSequenceFunctor)).hom.app j =
    ((𝟙 _ ≫ (Functor.mapSpectralSequenceCompIso T.op U.op
        (X.op.spectralSequence data.op)).hom) ≫
      (((T ⋙ U).op.mapSpectralObjectSpectralSequenceIso X.op data.op).hom ≫
        ((opSpectralSequenceIso data ((T ⋙ U).mapSpectralObject X)).hom ≫
          SpectralSequence.opMap
            ((T ⋙ U).mapSpectralObjectSpectralSequenceIso X data).hom))) ≫
      SpectralSequence.opMap
        (𝟙 _ ≫ (Functor.mapSpectralSequenceCompIso T U (X.spectralSequence data)).hom)
  rw [Functor.mapSpectralSequenceOpDiagramIso_hom_app,
    Functor.mapSpectralSequenceOpDiagramIso_hom_app]
  simpa only [Category.id_comp, Category.assoc] using
    mapSpectralObject_opFullChart_comp T U data X

end CategoryTheory.Abelian.SpectralObject
