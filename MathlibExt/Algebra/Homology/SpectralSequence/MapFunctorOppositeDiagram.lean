/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.MapFunctorOpposite
public import MathlibExt.Algebra.Homology.SpectralObject.CoefficientDiagramTransport
public import Mathlib.CategoryTheory.Whiskering

/-!
# Opposite exact coefficient transport over full sequence diagrams

The full exact coefficient/opposite comparison assembles over any diagram of
full spectral sequences. Native associators and opposite-composition maps
retain the original index functors. Naturality holds for arbitrary diagram
transformations, without invertibility or additional page assumptions.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uP uJ vJ

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {P : Type uP} {c : ℤ → ComplexShape P} {r₀ : ℤ}
  {J : Type uJ} [Category.{vJ} J]
  (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]

/-- Exact coefficient transport preserves original homology. -/
local instance diagramTarget_preservesHomology : T.PreservesHomology :=
  ((Functor.exact_tfae T).out 4 3).mp ⟨inferInstance, inferInstance⟩

/-- The opposite coefficient functor preserves finite limits. -/
local instance diagramTargetOp_preservesFiniteLimits : PreservesFiniteLimits T.op :=
  preservesFiniteLimits_op T

/-- The opposite coefficient functor preserves finite colimits. -/
local instance diagramTargetOp_preservesFiniteColimits : PreservesFiniteColimits T.op :=
  preservesFiniteColimits_op T

/-- Opposite coefficient transport preserves original homology. -/
local instance diagramTargetOp_preservesHomology : T.op.PreservesHomology :=
  ((Functor.exact_tfae T.op).out 4 3).mp ⟨inferInstance, inferInstance⟩

/-- Exact target transport commutes with taking the opposite of a full sequence
diagram, using the native full comparison and original index associators. -/
def mapSpectralSequenceOpDiagramIso (S : J ⥤ SpectralSequence C c r₀) :
    (S.op ⋙ SpectralSequence.opFunctor (C := C) (c := c) (r₀ := r₀)) ⋙
        T.op.mapSpectralSequenceFunctor ≅
      (S ⋙ T.mapSpectralSequenceFunctor).op ⋙
        SpectralSequence.opFunctor (C := D) (c := c) (r₀ := r₀) :=
  ((Functor.associator S.op
      (SpectralSequence.opFunctor (C := C) (c := c) (r₀ := r₀))
      T.op.mapSpectralSequenceFunctor ≪≫
    Functor.isoWhiskerLeft S.op (mapSpectralSequenceOpFunctorIso T)) ≪≫
    (Functor.associator S.op (T.mapSpectralSequenceFunctor (c := c) (r₀ := r₀)).op
      (SpectralSequence.opFunctor (C := D) (c := c) (r₀ := r₀))).symm) ≪≫
    Functor.isoWhiskerRight (Functor.opComp S T.mapSpectralSequenceFunctor).symm
      (SpectralSequence.opFunctor (C := D) (c := c) (r₀ := r₀))

/-- Each full diagram-comparison component is the actual original full exact
coefficient/opposite sequence comparison. -/
@[simp]
theorem mapSpectralSequenceOpDiagramIso_hom_app
    (S : J ⥤ SpectralSequence C c r₀) (j : Jᵒᵖ) :
    (mapSpectralSequenceOpDiagramIso T S).hom.app j =
      (mapSpectralSequenceOpIso T (S.obj (Opposite.unop j))).hom := by
  change ((𝟙 _ ≫ (mapSpectralSequenceOpIso T (S.obj (Opposite.unop j))).hom) ≫ 𝟙 _) ≫
      (SpectralSequence.opFunctor (C := D) (c := c) (r₀ := r₀)).map (𝟙 _) =
    (mapSpectralSequenceOpIso T (S.obj (Opposite.unop j))).hom
  simp only [Functor.map_id, Category.comp_id, Category.id_comp]

/-- Opposite target comparison commutes with an arbitrary transformation of
the original full sequence diagrams, preserving its mapped full morphisms. -/
theorem mapSpectralSequenceOpDiagramIso_naturality
    {S R : J ⥤ SpectralSequence C c r₀} (α : S ⟶ R) :
    Functor.whiskerRight
        (Functor.whiskerRight (NatTrans.op α)
          (SpectralSequence.opFunctor (C := C) (c := c) (r₀ := r₀)))
        T.op.mapSpectralSequenceFunctor ≫ (mapSpectralSequenceOpDiagramIso T S).hom =
      (mapSpectralSequenceOpDiagramIso T R).hom ≫
        Functor.whiskerRight (NatTrans.op (Functor.whiskerRight α T.mapSpectralSequenceFunctor))
          (SpectralSequence.opFunctor (C := D) (c := c) (r₀ := r₀)) := by
  apply NatTrans.ext
  funext j
  change T.op.mapSpectralSequenceHom (SpectralSequence.opMap (α.app (Opposite.unop j))) ≫
      (mapSpectralSequenceOpDiagramIso T S).hom.app j =
    (mapSpectralSequenceOpDiagramIso T R).hom.app j ≫
      SpectralSequence.opMap (T.mapSpectralSequenceHom (α.app (Opposite.unop j)))
  rw [mapSpectralSequenceOpDiagramIso_hom_app, mapSpectralSequenceOpDiagramIso_hom_app]
  exact mapSpectralSequenceOpIso_naturality T (α.app (Opposite.unop j))

end CategoryTheory.Functor

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {I : Type*} [Preorder I] {P : Type uP}
  {c : ℤ → ComplexShape P} {r₀ : ℤ}
  {J : Type uJ} [Category.{vJ} J]
  (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]

/-- Exact coefficient transport preserves the original page homology. -/
local instance bigDiagram_preservesHomology : T.PreservesHomology :=
  ((Functor.exact_tfae T).out 4 3).mp ⟨inferInstance, inferInstance⟩

/-- Opposite finite exactness gives the same homology preservation. -/
local instance bigDiagramOp_preservesFiniteLimits : PreservesFiniteLimits T.op :=
  preservesFiniteLimits_op T

/-- The opposite exact functor preserves finite colimits. -/
local instance bigDiagramOp_preservesFiniteColimits : PreservesFiniteColimits T.op :=
  preservesFiniteColimits_op T

/-- The opposite coefficient functor preserves page homology. -/
local instance bigDiagramOp_preservesHomology : T.op.PreservesHomology :=
  ((Functor.exact_tfae T.op).out 4 3).mp ⟨inferInstance, inferInstance⟩

/-- The original opposite diagram satisfies the same reversed support. -/
local instance bigDiagram_originalOp_support (data : SpectralSequenceDataCore I c r₀)
    (F : J ⥤ SpectralObject C I) [∀ j, (F.obj j).HasSpectralSequence data] :
    ∀ j, ((F.op ⋙ opFunctor (C := C) (I := I)).obj j).HasSpectralSequence data.op :=
  fun j => by
    change (F.obj (Opposite.unop j)).op.HasSpectralSequence data.op
    infer_instance

/-- The coefficient/opposite full diagram square commutes through the original
spectral-object charts. Each component is the proved full Φ/χ/κ square, and all
paths retain the same native index functors and successor-homology maps. -/
theorem coefficientOpSpectralSequenceDiagramIso_fullSquare
    (data : SpectralSequenceDataCore I c r₀)
    (F : J ⥤ SpectralObject C I) [∀ j, (F.obj j).HasSpectralSequence data] :
    (coefficientSpectralSequenceDiagramIso data.op T.op
        (F.op ⋙ opFunctor (C := C) (I := I))).hom ≫
          (coefficientOpSpectralSequenceDiagramIso data T F).hom =
      Functor.whiskerRight (opSpectralSequenceDiagramIso data F).hom
          T.op.mapSpectralSequenceFunctor ≫
        (Functor.mapSpectralSequenceOpDiagramIso T (spectralSequenceDiagram data F)).hom := by
  apply NatTrans.ext
  funext j
  change (T.op.mapSpectralObjectSpectralSequenceIso
        (F.obj (Opposite.unop j)).op data.op).hom ≫
      ((opSpectralSequenceIso data (T.mapSpectralObject (F.obj (Opposite.unop j)))).hom ≫
        SpectralSequence.opMap
          ((T.mapSpectralObjectSpectralSequenceIso (F.obj (Opposite.unop j)) data).hom)) =
    T.op.mapSpectralSequenceHom ((opSpectralSequenceIso data (F.obj (Opposite.unop j))).hom) ≫
      (Functor.mapSpectralSequenceOpDiagramIso T (spectralSequenceDiagram data F)).hom.app j
  rw [Functor.mapSpectralSequenceOpDiagramIso_hom_app]
  simpa only [Category.assoc] using mapSpectralObject_opFullChart T data (F.obj (Opposite.unop j))

end CategoryTheory.Abelian.SpectralObject
