/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactPostcompositionConnecting
public import MathlibExt.CategoryTheory.Abelian.RightDerived.LocalizationShortExactDiagrams
public import MathlibExt.CategoryTheory.Abelian.RightDerived.CompositionNaturality
public import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Objectwise derived connecting diagrams and exact target transport

The native ordinary derived connecting transformation gives a functor from
short exact sequences to arrows. Whiskering produces its actual objectwise
assembly over an arbitrary indexing category. Exact target postcomposition
identifies the two connecting diagrams through the existing ordinary derived
comparisons; it does not introduce a derived functor of the diagram category.

An arbitrary transformation of exact targets induces an actual connecting
diagram map. Its endpoint readers are the original derived coefficient maps,
proved through the canonical postcomposition naturality equations.
Native short-exact diagram evaluation supplies a second comparison with the
original component sequence, and its square commutes with exact target transport.
All source, target and indexing universes remain independent.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uJ vJ uC vC uD vD uE vE

namespace CategoryTheory.ShortComplex.ShortExactSequences

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C]

/-- The computed evaluation isomorphisms of short exact diagrams are natural
in the actual diagram maps, using the native short-complex counit. -/
def diagramEvaluationNatIso (j : J) :
    (diagramFunctor : (J ⥤ ShortExactSequences C) ⥤ _) ⋙ evaluationFunctor j ≅
      (evaluation J (ShortExactSequences C)).obj j :=
  NatIso.ofComponents (fun S => diagramEvaluationIso S j) (by
    intro S S' σ
    apply ObjectProperty.hom_ext
    exact NatTrans.congr_app
      ((ShortComplex.functorEquivalence J C).counitIso.hom.naturality
        (whiskerRight σ (ShortComplex.isShortExact C).ι)) j)

end CategoryTheory.ShortComplex.ShortExactSequences

namespace CategoryTheory.Functor

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]

/-- The ordinary connecting morphism is an actual arrow functor on short exact
sequences, with the original q-th and (q+1)-st derived endpoint maps. -/
def rightDerivedConnectingArrowFunctor (F : C ⥤ D) [F.Additive] (q : ℕ) :
    ShortComplex.ShortExactSequences C ⥤ Arrow D where
  obj S := Arrow.mk ((Functor.rightDerivedConnecting F q).app S)
  map φ := Arrow.homMk ((F.rightDerived q).map φ.hom.τ₃)
    ((F.rightDerived (q + 1)).map φ.hom.τ₁)
    ((Functor.rightDerivedConnecting F q).naturality φ)
  map_id S := by apply Arrow.hom_ext <;> simp
  map_comp φ ψ := by apply Arrow.hom_ext <;> simp

/-- Objectwise assembly of the native connecting arrows over any actual
diagram of short exact sequences. No derived diagram category is used. -/
def rightDerivedConnectingDiagramFunctor (F : C ⥤ D) [F.Additive] (q : ℕ) :
    (J ⥤ ShortComplex.ShortExactSequences C) ⥤ (J ⥤ Arrow D) :=
  (whiskeringRight J (ShortComplex.ShortExactSequences C) (Arrow D)).obj
    (rightDerivedConnectingArrowFunctor F q)

section ExactTarget

variable (F : C ⥤ D) [F.Additive] (G H : D ⥤ E) [G.Additive] [H.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- Exact target transport is an isomorphism of the actual connecting arrow
functors, built from the existing ordinary comparison and connecting square. -/
def rightDerivedConnectingArrowPostcompositionIso (q : ℕ) :
    rightDerivedConnectingArrowFunctor (F ⋙ G) q ≅
      rightDerivedConnectingArrowFunctor F q ⋙ G.mapArrow :=
  NatIso.ofComponents (fun S => Arrow.isoMk
    ((F.rightDerivedCompIso G q).app S.obj.X₃)
    ((F.rightDerivedCompIso G (q + 1)).app S.obj.X₁)
    (F.rightDerivedCompIso_hom_connecting_app G q S)) (by
      intro S S' φ
      apply Arrow.hom_ext
      · exact (F.rightDerivedCompIso G q).hom.naturality φ.hom.τ₃
      · exact (F.rightDerivedCompIso G (q + 1)).hom.naturality φ.hom.τ₁)

/-- The same comparison is an isomorphism of whole objectwise connecting diagrams. -/
def rightDerivedConnectingDiagramPostcompositionIso (q : ℕ) :
    rightDerivedConnectingDiagramFunctor (J := J) (F ⋙ G) q ≅
      rightDerivedConnectingDiagramFunctor F q ⋙
        (whiskeringRight J (Arrow D) (Arrow E)).obj G.mapArrow :=
  (whiskeringRight J (ShortComplex.ShortExactSequences C) (Arrow E)).mapIso
    (rightDerivedConnectingArrowPostcompositionIso F G q)

/-- The evaluated source endpoint is the canonical ordinary comparison at the
original third object, with its actual degree q. -/
theorem rightDerivedConnectingDiagramPostcompositionIso_left (q : ℕ)
    (S : J ⥤ ShortComplex.ShortExactSequences C) (j : J) :
    (((rightDerivedConnectingDiagramPostcompositionIso F G q).hom.app S).app j).left =
      (F.rightDerivedCompIso G q).hom.app (S.obj j).obj.X₃ := rfl

/-- The evaluated target endpoint uses the same first object and degree q+1. -/
theorem rightDerivedConnectingDiagramPostcompositionIso_right (q : ℕ)
    (S : J ⥤ ShortComplex.ShortExactSequences C) (j : J) :
    (((rightDerivedConnectingDiagramPostcompositionIso F G q).hom.app S).app j).right =
      (F.rightDerivedCompIso G (q + 1)).hom.app (S.obj j).obj.X₁ := rfl

/-- A target transformation acts on connecting arrows through the canonical
comparison and its inverse. The endpoint readers below identify the original maps. -/
def rightDerivedConnectingArrowTargetMap (β : G ⟶ H) (q : ℕ) :
    rightDerivedConnectingArrowFunctor (F ⋙ G) q ⟶
      rightDerivedConnectingArrowFunctor (F ⋙ H) q :=
  ((rightDerivedConnectingArrowPostcompositionIso F G q).hom ≫
    whiskerLeft (rightDerivedConnectingArrowFunctor F q)
      ((Functor.mapArrowFunctor D E).map β)) ≫
    (rightDerivedConnectingArrowPostcompositionIso F H q).inv

/-- The conjugated source endpoint is the actual q-th derived coefficient map. -/
theorem rightDerivedConnectingArrowTargetMap_left (β : G ⟶ H) (q : ℕ)
    (S : ShortComplex.ShortExactSequences C) :
    ((rightDerivedConnectingArrowTargetMap F G H β q).app S).left =
      (NatTrans.rightDerived (whiskerLeft F β) q).app S.obj.X₃ := by
  change ((F.rightDerivedCompIso G q).hom.app S.obj.X₃ ≫
      β.app ((F.rightDerived q).obj S.obj.X₃)) ≫
      (F.rightDerivedCompIso H q).inv.app S.obj.X₃ = _
  rw [← rightDerivedCompIso_hom_naturality_target_app F G H β q S.obj.X₃,
    Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

/-- The conjugated target endpoint is the actual (q+1)-st derived coefficient map. -/
theorem rightDerivedConnectingArrowTargetMap_right (β : G ⟶ H) (q : ℕ)
    (S : ShortComplex.ShortExactSequences C) :
    ((rightDerivedConnectingArrowTargetMap F G H β q).app S).right =
      (NatTrans.rightDerived (whiskerLeft F β) (q + 1)).app S.obj.X₁ := by
  change ((F.rightDerivedCompIso G (q + 1)).hom.app S.obj.X₁ ≫
      β.app ((F.rightDerived (q + 1)).obj S.obj.X₁)) ≫
      (F.rightDerivedCompIso H (q + 1)).inv.app S.obj.X₁ = _
  rw [← rightDerivedCompIso_hom_naturality_target_app F G H β (q + 1) S.obj.X₁,
    Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

/-- The actual target coefficient map is assembled over all diagram objects. -/
def rightDerivedConnectingDiagramTargetMap (β : G ⟶ H) (q : ℕ) :
    rightDerivedConnectingDiagramFunctor (J := J) (F ⋙ G) q ⟶
      rightDerivedConnectingDiagramFunctor (F ⋙ H) q :=
  (whiskeringRight J (ShortComplex.ShortExactSequences C) (Arrow E)).map
    (rightDerivedConnectingArrowTargetMap F G H β q)

/-- Both endpoint readers retain the same derived target coefficient map at
every original short exact component, before and after the connecting arrow. -/
theorem rightDerivedConnectingDiagramTargetMap_endpoints (β : G ⟶ H) (q : ℕ)
    (S : J ⥤ ShortComplex.ShortExactSequences C) (j : J) :
    (((rightDerivedConnectingDiagramTargetMap F G H β q).app S).app j).left =
        (NatTrans.rightDerived (whiskerLeft F β) q).app (S.obj j).obj.X₃ ∧
      (((rightDerivedConnectingDiagramTargetMap F G H β q).app S).app j).right =
        (NatTrans.rightDerived (whiskerLeft F β) (q + 1)).app (S.obj j).obj.X₁ :=
  ⟨rightDerivedConnectingArrowTargetMap_left F G H β q (S.obj j),
    rightDerivedConnectingArrowTargetMap_right F G H β q (S.obj j)⟩

/-- The assembled target map commutes with the actual exact-target comparison. -/
@[reassoc]
theorem rightDerivedConnectingDiagramPostcompositionIso_target_naturality
    (β : G ⟶ H) (q : ℕ) :
    rightDerivedConnectingDiagramTargetMap (J := J) F G H β q ≫
        (rightDerivedConnectingDiagramPostcompositionIso F H q).hom =
      (rightDerivedConnectingDiagramPostcompositionIso F G q).hom ≫
        whiskerLeft (rightDerivedConnectingDiagramFunctor F q)
          ((whiskeringRight J (Arrow D) (Arrow E)).map
            ((Functor.mapArrowFunctor D E).map β)) := by
  apply NatTrans.ext
  funext S
  apply NatTrans.ext
  funext j
  change (((rightDerivedConnectingArrowPostcompositionIso F G q).hom.app (S.obj j) ≫
      ((Functor.mapArrowFunctor D E).map β).app
        ((rightDerivedConnectingArrowFunctor F q).obj (S.obj j))) ≫
      (rightDerivedConnectingArrowPostcompositionIso F H q).inv.app (S.obj j)) ≫
      (rightDerivedConnectingArrowPostcompositionIso F H q).hom.app (S.obj j) = _
  rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

end ExactTarget

/-- The native sequence-evaluation counit induces the actual connecting-arrow
comparison with each original component sequence. -/
def rightDerivedConnectingDiagramEvaluationIso (F : C ⥤ D) [F.Additive] (q : ℕ) (j : J) :
    (ShortComplex.ShortExactSequences.diagramFunctor :
        (J ⥤ ShortComplex.ShortExactSequences C) ⥤ _) ⋙
      ShortComplex.ShortExactSequences.evaluationFunctor j ⋙
        rightDerivedConnectingArrowFunctor F q ≅
      rightDerivedConnectingDiagramFunctor F q ⋙ (evaluation J (Arrow D)).obj j :=
  isoWhiskerRight (ShortComplex.ShortExactSequences.diagramEvaluationNatIso j)
    (rightDerivedConnectingArrowFunctor F q)

/-- The evaluation source reader is the original derived map of the native
third-component sequence comparison, rather than a chosen diagram-derived map. -/
theorem rightDerivedConnectingDiagramEvaluationIso_left (F : C ⥤ D) [F.Additive]
    (q : ℕ) (j : J) (S : J ⥤ ShortComplex.ShortExactSequences C) :
    ((rightDerivedConnectingDiagramEvaluationIso F q j).hom.app S).left =
      (F.rightDerived q).map
        (ShortComplex.ShortExactSequences.diagramEvaluationIso S j).hom.hom.τ₃ := rfl

/-- The target reader uses that same native first-component map in degree q+1. -/
theorem rightDerivedConnectingDiagramEvaluationIso_right (F : C ⥤ D) [F.Additive]
    (q : ℕ) (j : J) (S : J ⥤ ShortComplex.ShortExactSequences C) :
    ((rightDerivedConnectingDiagramEvaluationIso F q j).hom.app S).right =
      (F.rightDerived (q + 1)).map
        (ShortComplex.ShortExactSequences.diagramEvaluationIso S j).hom.hom.τ₁ := rfl

/-- Exact target transport commutes with the actual native evaluation reader,
using naturality of the same ordinary connecting-arrow comparison. -/
@[reassoc]
theorem rightDerivedConnectingDiagramPostcompositionIso_evaluation
    (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (q : ℕ) (j : J) (S : J ⥤ ShortComplex.ShortExactSequences C) :
    (rightDerivedConnectingDiagramEvaluationIso (F ⋙ G) q j).hom.app S ≫
        ((rightDerivedConnectingDiagramPostcompositionIso F G q).hom.app S).app j =
      (rightDerivedConnectingArrowPostcompositionIso F G q).hom.app
          ((ShortComplex.ShortExactSequences.evaluationFunctor j).obj
            (ShortComplex.ShortExactSequences.diagramFunctor.obj S)) ≫
        G.mapArrow.map ((rightDerivedConnectingDiagramEvaluationIso F q j).hom.app S) :=
  (rightDerivedConnectingArrowPostcompositionIso F G q).hom.naturality
    (ShortComplex.ShortExactSequences.diagramEvaluationIso S j).hom

end CategoryTheory.Functor
