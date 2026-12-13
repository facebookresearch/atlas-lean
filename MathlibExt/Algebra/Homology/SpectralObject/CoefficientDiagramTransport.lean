/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.DiagramReindexing
public import MathlibExt.Algebra.Homology.SpectralSequence.MapFunctorCoherence

/-!
# Exact coefficient transport of full spectral-sequence diagrams

An exact additive functor between abelian coefficient categories preserves
homology. Its canonical full spectral-sequence comparison therefore assembles
over a supported diagram of spectral objects. This comparison commutes with
diagram transformations and arbitrary reindexing.

Applying opposite or unop to the transported diagram retains these same full
comparisons and original maps. Identity and successive coefficient transports
use the existing canonical homology comparisons. Only the native category
structure of full spectral sequences is used.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uE vE uI uP uJ vJ uK vK

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {I : Type uI} [Preorder I] {P : Type uP}
  {c : ℤ → ComplexShape P} {r₀ : ℤ}
  {J : Type uJ} [Category.{vJ} J]
  {K : Type uK} [Category.{vK} K]

/-- Finite exactness gives homology preservation in the coefficient category. -/
local instance coefficientTarget_preservesHomology (T : C ⥤ D)
    [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T] :
    T.PreservesHomology :=
  ((Functor.exact_tfae T).out 4 3).mp ⟨inferInstance, inferInstance⟩

/-- Exact coefficient transport retains the original objectwise support. -/
local instance coefficientDiagram_support (data : SpectralSequenceDataCore I c r₀)
    (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    (F : J ⥤ SpectralObject C I) [∀ j, (F.obj j).HasSpectralSequence data] :
    ∀ j, ((F ⋙ T.spectralObjectFunctor).obj j).HasSpectralSequence data :=
  fun j => by
    change (T.mapSpectralObject (F.obj j)).HasSpectralSequence data
    infer_instance

/-- Reindexing uses the same supported spectral object at the image index. -/
local instance coefficientReindex_support (data : SpectralSequenceDataCore I c r₀)
    (L : K ⥤ J) (F : J ⥤ SpectralObject C I)
    [∀ j, (F.obj j).HasSpectralSequence data] :
    ∀ k, ((L ⋙ F).obj k).HasSpectralSequence data :=
  fun k => by
    change (F.obj (L.obj k)).HasSpectralSequence data
    infer_instance

/-- The mapped full sequence diagram identifies with the full sequences of
the mapped spectral-object diagram, through the original canonical comparison. -/
def coefficientSpectralSequenceDiagramIso (data : SpectralSequenceDataCore I c r₀)
    (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    (F : J ⥤ SpectralObject C I) [∀ j, (F.obj j).HasSpectralSequence data] :
    spectralSequenceDiagram data F ⋙ T.mapSpectralSequenceFunctor ≅
      spectralSequenceDiagram data (F ⋙ T.spectralObjectFunctor) :=
  NatIso.ofComponents
    (fun j => T.mapSpectralObjectSpectralSequenceIso (F.obj j) data)
    (by
      intro i j f
      change T.mapSpectralSequenceHom ((F.map f).spectralSequenceMap data) ≫
          (T.mapSpectralObjectSpectralSequenceIso (F.obj j) data).hom =
        (T.mapSpectralObjectSpectralSequenceIso (F.obj i) data).hom ≫
          (T.mapSpectralObjectHom (F.map f)).spectralSequenceMap data
      exact T.mapSpectralObjectSpectralSequenceIso_full_naturality data (F.map f))

/-- The exact coefficient comparison commutes with arbitrary transformations
of the original supported diagrams, using their actual full maps. -/
@[reassoc]
theorem coefficientSpectralSequenceDiagramIso_naturality
    (data : SpectralSequenceDataCore I c r₀)
    (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    {F G : J ⥤ SpectralObject C I}
    [∀ j, (F.obj j).HasSpectralSequence data] [∀ j, (G.obj j).HasSpectralSequence data]
    (α : F ⟶ G) :
    Functor.whiskerRight (spectralSequenceDiagramMap data α) T.mapSpectralSequenceFunctor ≫
        (coefficientSpectralSequenceDiagramIso data T G).hom =
      (coefficientSpectralSequenceDiagramIso data T F).hom ≫
        spectralSequenceDiagramMap data (Functor.whiskerRight α T.spectralObjectFunctor) := by
  apply NatTrans.ext
  funext j
  change T.mapSpectralSequenceHom ((α.app j).spectralSequenceMap data) ≫
      (T.mapSpectralObjectSpectralSequenceIso (G.obj j) data).hom =
    (T.mapSpectralObjectSpectralSequenceIso (F.obj j) data).hom ≫
      (T.mapSpectralObjectHom (α.app j)).spectralSequenceMap data
  exact T.mapSpectralObjectSpectralSequenceIso_full_naturality data (α.app j)

/-- Reindexing before or after exact coefficient transport gives the same
comparison through the native associators of the two diagram routes. -/
theorem coefficientSpectralSequenceDiagramIso_reindex
    (data : SpectralSequenceDataCore I c r₀)
    (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    (L : K ⥤ J) (F : J ⥤ SpectralObject C I)
    [∀ j, (F.obj j).HasSpectralSequence data] :
    ((coefficientSpectralSequenceDiagramIso data T (L ⋙ F)).hom ≫
        spectralSequenceDiagramMap data
          (Functor.associator L F T.spectralObjectFunctor).hom) ≫
            (reindexSpectralSequenceDiagramIso data L (F ⋙ T.spectralObjectFunctor)).hom =
      (Functor.whiskerRight (reindexSpectralSequenceDiagramIso data L F).hom
          T.mapSpectralSequenceFunctor ≫
        (Functor.associator L (spectralSequenceDiagram data F)
          T.mapSpectralSequenceFunctor).hom) ≫
            Functor.whiskerLeft L (coefficientSpectralSequenceDiagramIso data T F).hom := by
  apply NatTrans.ext
  funext k
  let X := F.obj (L.obj k)
  change ((T.mapSpectralObjectSpectralSequenceIso X data).hom ≫
      (𝟙 (T.mapSpectralObject X)).spectralSequenceMap data) ≫ 𝟙 _ =
    (T.mapSpectralSequenceFunctor.map (𝟙 (X.spectralSequence data)) ≫ 𝟙 _) ≫
      (T.mapSpectralObjectSpectralSequenceIso X data).hom
  simp only [Hom.spectralSequenceMap_id, Functor.map_id, Category.id_comp, Category.comp_id]

/-- Opposite support of a mapped diagram is obtained from its original support. -/
local instance oppositeCoefficientDiagram_support
    (data : SpectralSequenceDataCore I c r₀)
    (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    (F : J ⥤ SpectralObject C I) [∀ j, (F.obj j).HasSpectralSequence data] :
    ∀ j, (((F ⋙ T.spectralObjectFunctor).op ⋙
      opFunctor (C := D) (I := I)).obj j).HasSpectralSequence data.op :=
  fun j => by
    change (T.mapSpectralObject (F.obj (Opposite.unop j))).op.HasSpectralSequence data.op
    infer_instance

/-- Apply opposite after exact coefficient transport, retaining the full
opposite comparison and the transported canonical sequence comparison. -/
def coefficientOpSpectralSequenceDiagramIso (data : SpectralSequenceDataCore I c r₀)
    (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    (F : J ⥤ SpectralObject C I) [∀ j, (F.obj j).HasSpectralSequence data] :
    spectralSequenceDiagram data.op ((F ⋙ T.spectralObjectFunctor).op ⋙
        opFunctor (C := D) (I := I)) ≅
      (spectralSequenceDiagram data F ⋙ T.mapSpectralSequenceFunctor).op ⋙
        CategoryTheory.SpectralSequence.opFunctor (C := D) (c := c) (r₀ := r₀) :=
  opSpectralSequenceDiagramIso data (F ⋙ T.spectralObjectFunctor) ≪≫
    Functor.isoWhiskerRight (NatIso.op (coefficientSpectralSequenceDiagramIso data T F))
      (CategoryTheory.SpectralSequence.opFunctor (C := D) (c := c) (r₀ := r₀))

/-- Opposite coefficient transport commutes with the same arbitrary diagram
transformations, with the source and target reversed by opposite. -/
theorem coefficientOpSpectralSequenceDiagramIso_naturality
    (data : SpectralSequenceDataCore I c r₀)
    (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    {F G : J ⥤ SpectralObject C I}
    [∀ j, (F.obj j).HasSpectralSequence data] [∀ j, (G.obj j).HasSpectralSequence data]
    (α : F ⟶ G) :
    spectralSequenceDiagramMap data.op
        (Functor.whiskerRight (NatTrans.op
          (Functor.whiskerRight α T.spectralObjectFunctor))
          (opFunctor (C := D) (I := I))) ≫
            (coefficientOpSpectralSequenceDiagramIso data T F).hom =
      (coefficientOpSpectralSequenceDiagramIso data T G).hom ≫
        Functor.whiskerRight (NatTrans.op
          (Functor.whiskerRight (spectralSequenceDiagramMap data α) T.mapSpectralSequenceFunctor))
          (CategoryTheory.SpectralSequence.opFunctor (C := D) (c := c) (r₀ := r₀)) := by
  apply NatTrans.ext
  funext j
  let X := F.obj (Opposite.unop j)
  let Y := G.obj (Opposite.unop j)
  let φ := α.app (Opposite.unop j)
  have h := T.mapSpectralObjectSpectralSequenceIso_full_naturality data φ
  have hop : CategoryTheory.SpectralSequence.opMap
        ((T.mapSpectralObjectHom φ).spectralSequenceMap data) ≫
          CategoryTheory.SpectralSequence.opMap
            (T.mapSpectralObjectSpectralSequenceIso X data).hom =
      CategoryTheory.SpectralSequence.opMap (T.mapSpectralObjectSpectralSequenceIso Y data).hom ≫
        CategoryTheory.SpectralSequence.opMap
          (T.mapSpectralSequenceHom (φ.spectralSequenceMap data)) := by
    simpa only [CategoryTheory.SpectralSequence.opMap_comp] using
      congrArg CategoryTheory.SpectralSequence.opMap h.symm
  change (opMap (T.mapSpectralObjectHom φ)).spectralSequenceMap data.op ≫
      ((opSpectralSequenceIso data (T.mapSpectralObject X)).hom ≫
        CategoryTheory.SpectralSequence.opMap
          (T.mapSpectralObjectSpectralSequenceIso X data).hom) =
    ((opSpectralSequenceIso data (T.mapSpectralObject Y)).hom ≫
      CategoryTheory.SpectralSequence.opMap
        (T.mapSpectralObjectSpectralSequenceIso Y data).hom) ≫
      CategoryTheory.SpectralSequence.opMap
        (T.mapSpectralSequenceHom (φ.spectralSequenceMap data))
  rw [← Category.assoc, opSpectralSequenceIso_naturality, Category.assoc, hop, ← Category.assoc]

/-- Unop support of a mapped opposite-coefficient diagram is inherited. -/
local instance unopCoefficientDiagram_support
    (data : SpectralSequenceDataCore I c r₀)
    (T : C ⥤ Dᵒᵖ) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    (F : J ⥤ SpectralObject C I) [∀ j, (F.obj j).HasSpectralSequence data] :
    ∀ j, (((F ⋙ T.spectralObjectFunctor).op ⋙
      unopFunctor (C := D) (I := I)).obj j).HasSpectralSequence data.op :=
  fun j => by
    change (T.mapSpectralObject (F.obj (Opposite.unop j))).unop.HasSpectralSequence data.op
    infer_instance

/-- Apply unop after exact transport to opposite coefficients, retaining the
same original full sequence maps and canonical comparison. -/
def coefficientUnopSpectralSequenceDiagramIso (data : SpectralSequenceDataCore I c r₀)
    (T : C ⥤ Dᵒᵖ) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    (F : J ⥤ SpectralObject C I) [∀ j, (F.obj j).HasSpectralSequence data] :
    spectralSequenceDiagram data.op ((F ⋙ T.spectralObjectFunctor).op ⋙
        unopFunctor (C := D) (I := I)) ≅
      (spectralSequenceDiagram data F ⋙ T.mapSpectralSequenceFunctor).op ⋙
        CategoryTheory.SpectralSequence.unopFunctor (C := D) (c := c) (r₀ := r₀) :=
  unopSpectralSequenceDiagramIso data (F ⋙ T.spectralObjectFunctor) ≪≫
    Functor.isoWhiskerRight (NatIso.op (coefficientSpectralSequenceDiagramIso data T F))
      (CategoryTheory.SpectralSequence.unopFunctor (C := D) (c := c) (r₀ := r₀))

/-- Unop coefficient transport is natural for arbitrary transformations of
the supported source diagrams, using the same full comparison maps. -/
theorem coefficientUnopSpectralSequenceDiagramIso_naturality
    (data : SpectralSequenceDataCore I c r₀)
    (T : C ⥤ Dᵒᵖ) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    {F G : J ⥤ SpectralObject C I}
    [∀ j, (F.obj j).HasSpectralSequence data] [∀ j, (G.obj j).HasSpectralSequence data]
    (α : F ⟶ G) :
    spectralSequenceDiagramMap data.op
        (Functor.whiskerRight (NatTrans.op
          (Functor.whiskerRight α T.spectralObjectFunctor))
          (unopFunctor (C := D) (I := I))) ≫
            (coefficientUnopSpectralSequenceDiagramIso data T F).hom =
      (coefficientUnopSpectralSequenceDiagramIso data T G).hom ≫
        Functor.whiskerRight (NatTrans.op
          (Functor.whiskerRight (spectralSequenceDiagramMap data α) T.mapSpectralSequenceFunctor))
          (CategoryTheory.SpectralSequence.unopFunctor (C := D) (c := c) (r₀ := r₀)) := by
  apply NatTrans.ext
  funext j
  let X := F.obj (Opposite.unop j)
  let Y := G.obj (Opposite.unop j)
  let φ := α.app (Opposite.unop j)
  have h := T.mapSpectralObjectSpectralSequenceIso_full_naturality data φ
  have hu : CategoryTheory.SpectralSequence.unopMap
        ((T.mapSpectralObjectHom φ).spectralSequenceMap data) ≫
          CategoryTheory.SpectralSequence.unopMap
            (T.mapSpectralObjectSpectralSequenceIso X data).hom =
      CategoryTheory.SpectralSequence.unopMap (T.mapSpectralObjectSpectralSequenceIso Y data).hom ≫
        CategoryTheory.SpectralSequence.unopMap
          (T.mapSpectralSequenceHom (φ.spectralSequenceMap data)) := by
    simpa only [CategoryTheory.SpectralSequence.unopMap_comp] using
      congrArg CategoryTheory.SpectralSequence.unopMap h.symm
  change (unopMap (T.mapSpectralObjectHom φ)).spectralSequenceMap data.op ≫
      ((unopSpectralSequenceIso data (T.mapSpectralObject X)).hom ≫
        CategoryTheory.SpectralSequence.unopMap
          (T.mapSpectralObjectSpectralSequenceIso X data).hom) =
    ((unopSpectralSequenceIso data (T.mapSpectralObject Y)).hom ≫
      CategoryTheory.SpectralSequence.unopMap
        (T.mapSpectralObjectSpectralSequenceIso Y data).hom) ≫
      CategoryTheory.SpectralSequence.unopMap
        (T.mapSpectralSequenceHom (φ.spectralSequenceMap data))
  rw [← Category.assoc, unopSpectralSequenceIso_naturality, Category.assoc, hu, ← Category.assoc]

/-- Successive exact coefficient transports of a full diagram compare with
transport through the composite by the existing canonical homology comparison. -/
def coefficientCompositeFullDiagramIso
    (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    (U : D ⥤ E) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    (S : J ⥤ CategoryTheory.SpectralSequence C c r₀) :
    (S ⋙ T.mapSpectralSequenceFunctor) ⋙ U.mapSpectralSequenceFunctor ≅
      S ⋙ (T ⋙ U).mapSpectralSequenceFunctor :=
  Functor.associator S T.mapSpectralSequenceFunctor U.mapSpectralSequenceFunctor ≪≫
    Functor.isoWhiskerLeft S (Functor.mapSpectralSequenceCompFunctorIso T U)

/-- The composite coefficient comparison is natural for arbitrary transformations
of the original full sequence diagrams, including their successor maps. -/
theorem coefficientCompositeFullDiagramIso_naturality
    (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    (U : D ⥤ E) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    {S R : J ⥤ CategoryTheory.SpectralSequence C c r₀} (α : S ⟶ R) :
    Functor.whiskerRight (Functor.whiskerRight α T.mapSpectralSequenceFunctor)
        U.mapSpectralSequenceFunctor ≫ (coefficientCompositeFullDiagramIso T U R).hom =
      (coefficientCompositeFullDiagramIso T U S).hom ≫
        Functor.whiskerRight α (T ⋙ U).mapSpectralSequenceFunctor := by
  apply NatTrans.ext
  funext j
  change U.mapSpectralSequenceHom (T.mapSpectralSequenceHom (α.app j)) ≫
      (𝟙 _ ≫ (Functor.mapSpectralSequenceCompIso T U (R.obj j)).hom) =
    (𝟙 _ ≫ (Functor.mapSpectralSequenceCompIso T U (S.obj j)).hom) ≫
      (T ⋙ U).mapSpectralSequenceHom (α.app j)
  simp only [Category.id_comp]
  exact Functor.mapSpectralSequenceCompIso_naturality T U (α.app j)

/-- Composite coefficient transport commutes with arbitrary index restriction,
using the native associators and the same canonical composite comparison. -/
theorem coefficientCompositeFullDiagramIso_reindex
    (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    (U : D ⥤ E) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    (L : K ⥤ J) (S : J ⥤ CategoryTheory.SpectralSequence C c r₀) :
    (coefficientCompositeFullDiagramIso T U (L ⋙ S)).hom ≫
        (Functor.associator L S (T ⋙ U).mapSpectralSequenceFunctor).hom =
      (Functor.whiskerRight
          (Functor.associator L S T.mapSpectralSequenceFunctor).hom U.mapSpectralSequenceFunctor ≫
        (Functor.associator L (S ⋙ T.mapSpectralSequenceFunctor)
          U.mapSpectralSequenceFunctor).hom) ≫
            Functor.whiskerLeft L (coefficientCompositeFullDiagramIso T U S).hom := by
  apply NatTrans.ext
  funext k
  let X := S.obj (L.obj k)
  change (𝟙 _ ≫ (Functor.mapSpectralSequenceCompIso T U X).hom) ≫ 𝟙 _ =
    (U.mapSpectralSequenceFunctor.map (𝟙 (T.mapSpectralSequence X)) ≫ 𝟙 _) ≫
      (𝟙 _ ≫ (Functor.mapSpectralSequenceCompIso T U X).hom)
  simp only [Functor.map_id, Category.comp_id, Category.id_comp]

/-- The identity coefficient functor identifies with the original full diagram
through the existing identity homology comparison and native right unitor. -/
def coefficientIdentityFullDiagramIso (S : J ⥤ CategoryTheory.SpectralSequence C c r₀) :
    S ⋙ (𝟭 C).mapSpectralSequenceFunctor ≅ S :=
  Functor.isoWhiskerLeft S
      (Functor.mapSpectralSequenceIdFunctorIso (C := C) (c := c) (r₀ := r₀)) ≪≫
    Functor.rightUnitor S

end CategoryTheory.Abelian.SpectralObject
