/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.CochainReaderSourceTargetNaturality

/-!
# Cochain-reader naturality over arbitrary model diagrams

A diagram of cochain models, a diagram of source objects and a natural
transformation between their homology and derived diagrams specify the
original readers. Exact target transport retains their naturality. Source
and target coefficient squares assemble over the same model diagrams,
and the transport is additive in the supplied natural transformation.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uJ vJ uC vC uD vD uE vE uI

namespace CategoryTheory.Functor

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {I : Type uI} (c : ComplexShape I) (i : I)
  (F : C ⥤ D) [F.Additive]
  (U : D ⥤ E) [U.Additive] [U.PreservesHomology]
  (K : J ⥤ HomologicalComplex C c) (X : J ⥤ C) (n : ℕ)

/-- Transport the specified natural readers on the same cochain and object diagrams. -/
def cochainDerivedReaderTargetTransport_diagram
    (r : K ⋙ F.mapHomologicalComplex c ⋙ HomologicalComplex.homologyFunctor D c i ⟶
      X ⋙ F.rightDerived n) :
    K ⋙ (F ⋙ U).mapHomologicalComplex c ⋙ HomologicalComplex.homologyFunctor E c i ⟶
      X ⋙ (F ⋙ U).rightDerived n where
  app j := cochainDerivedReaderTargetTransport c i F U (K.obj j) n (X.obj j) (r.app j)
  naturality {j k} f :=
    cochainDerivedReaderTargetTransport_square c i F U (K.obj j) n (X.obj j) (r.app j)
      (K.map f) (X.map f) (r.app k) (r.naturality f)

/-- Every diagram component retains its specified original reader and model. -/
theorem cochainDerivedReaderTargetTransport_diagram_app
    (r : K ⋙ F.mapHomologicalComplex c ⋙ HomologicalComplex.homologyFunctor D c i ⟶
      X ⋙ F.rightDerived n) (j : J) :
    (cochainDerivedReaderTargetTransport_diagram c i F U K X n r).app j =
      cochainDerivedReaderTargetTransport c i F U (K.obj j) n (X.obj j) (r.app j) := rfl

/-- The diagram transport sends the zero original reader to zero. -/
theorem cochainDerivedReaderTargetTransport_diagram_zero :
    cochainDerivedReaderTargetTransport_diagram c i F U K X n 0 = 0 := by
  apply NatTrans.ext
  funext j
  change cochainDerivedReaderTargetTransport c i F U (K.obj j) n (X.obj j) 0 = 0
  simp only [cochainDerivedReaderTargetTransport, Functor.map_zero, comp_zero, zero_comp]

/-- The diagram transport is additive in the specified original readers. -/
theorem cochainDerivedReaderTargetTransport_diagram_add
    (r s : K ⋙ F.mapHomologicalComplex c ⋙ HomologicalComplex.homologyFunctor D c i ⟶
      X ⋙ F.rightDerived n) :
    cochainDerivedReaderTargetTransport_diagram c i F U K X n (r + s) =
      cochainDerivedReaderTargetTransport_diagram c i F U K X n r +
        cochainDerivedReaderTargetTransport_diagram c i F U K X n s := by
  apply NatTrans.ext
  funext j
  change cochainDerivedReaderTargetTransport c i F U (K.obj j) n (X.obj j)
      (r.app j + s.app j) = _
  simp only [cochainDerivedReaderTargetTransport, Functor.map_add,
    Preadditive.comp_add, Preadditive.add_comp]

/-- A supplied source-coefficient square transports over every model in the diagram. -/
theorem cochainDerivedReaderTargetTransport_diagram_source_naturality
    (G : C ⥤ D) [G.Additive] (α : F ⟶ G)
    (r : K ⋙ F.mapHomologicalComplex c ⋙ HomologicalComplex.homologyFunctor D c i ⟶
      X ⋙ F.rightDerived n)
    (s : K ⋙ G.mapHomologicalComplex c ⋙ HomologicalComplex.homologyFunctor D c i ⟶
      X ⋙ G.rightDerived n)
    (h : whiskerLeft K (whiskerRight (NatTrans.mapHomologicalComplex α c)
        (HomologicalComplex.homologyFunctor D c i)) ≫ s =
      r ≫ whiskerLeft X (NatTrans.rightDerived α n)) :
    whiskerLeft K (whiskerRight (NatTrans.mapHomologicalComplex (whiskerRight α U) c)
        (HomologicalComplex.homologyFunctor E c i)) ≫
        cochainDerivedReaderTargetTransport_diagram c i G U K X n s =
      cochainDerivedReaderTargetTransport_diagram c i F U K X n r ≫
        whiskerLeft X (NatTrans.rightDerived (whiskerRight α U) n) := by
  apply NatTrans.ext
  funext j
  exact cochainDerivedReaderTargetTransport_source_naturality c i F G U α (K.obj j) n
    (X.obj j) (r.app j) (s.app j) (congrArg (fun q => q.app j) h)

/-- Mixed source and target coefficient squares use the same original model diagrams. -/
theorem cochainDerivedReaderTargetTransport_diagram_mixed_naturality
    (G : C ⥤ D) [G.Additive] (α : F ⟶ G)
    (V : D ⥤ E) [V.Additive] [V.PreservesHomology] (τ : U ⟶ V)
    (r : K ⋙ F.mapHomologicalComplex c ⋙ HomologicalComplex.homologyFunctor D c i ⟶
      X ⋙ F.rightDerived n)
    (s : K ⋙ G.mapHomologicalComplex c ⋙ HomologicalComplex.homologyFunctor D c i ⟶
      X ⋙ G.rightDerived n)
    (h : whiskerLeft K (whiskerRight (NatTrans.mapHomologicalComplex α c)
        (HomologicalComplex.homologyFunctor D c i)) ≫ s =
      r ≫ whiskerLeft X (NatTrans.rightDerived α n)) :
    whiskerLeft K (whiskerRight
        (NatTrans.mapHomologicalComplex (whiskerRight α U ≫ whiskerLeft G τ) c)
        (HomologicalComplex.homologyFunctor E c i)) ≫
        cochainDerivedReaderTargetTransport_diagram c i G V K X n s =
      cochainDerivedReaderTargetTransport_diagram c i F U K X n r ≫
        whiskerLeft X (NatTrans.rightDerived (whiskerRight α U ≫ whiskerLeft G τ) n) := by
  apply NatTrans.ext
  funext j
  exact cochainDerivedReaderTargetTransport_mixed_naturality c i F G U α (K.obj j) n
    (X.obj j) (r.app j) V τ (s.app j) (congrArg (fun q => q.app j) h)

end CategoryTheory.Functor
