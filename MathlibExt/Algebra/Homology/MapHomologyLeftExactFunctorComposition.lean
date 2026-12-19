/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MapHomologyLeftExactFunctor

/-!
# Coherent functor composition of actual homology edges

Native functor associators and the native prolongation-composition
isomorphism package the two-stage forward edge. The result equals the
original composite-functor edge as a natural transformation. Three-stage
composition and natural-transformation squares retain this same actual
formula, without an exact-functor assumption.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uE vE uB vB uI

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C] [CategoryWithHomology C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D] [CategoryWithHomology D]
  {E : Type uE} [Category.{vE} E] [HasZeroMorphisms E] [CategoryWithHomology E]
  {B : Type uB} [Category.{vB} B] [HasZeroMorphisms B] [CategoryWithHomology B]
  {I : Type uI} (c : ComplexShape I) (n : I)
  (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesFiniteLimits F]
  (G : D ⥤ E) [G.PreservesZeroMorphisms] [PreservesFiniteLimits G]

/-- The actual two-stage edge, with all source and target functor identifications native. -/
def leftExactHomologyEdgeCompositionNatTrans :
    (F ⋙ G).mapHomologicalComplex c ⋙ homologyFunctor E c n ⟶
      homologyFunctor C c n ⋙ (F ⋙ G) :=
  whiskerRight (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).inv (homologyFunctor E c n) ≫
    (Functor.associator (F.mapHomologicalComplex c) (G.mapHomologicalComplex c) (homologyFunctor E c n)).hom ≫
    whiskerLeft (F.mapHomologicalComplex c) (leftExactHomologyEdgeNatTrans c n G) ≫
    (Functor.associator (F.mapHomologicalComplex c) (homologyFunctor D c n) G).inv ≫
    whiskerRight (leftExactHomologyEdgeNatTrans c n F) G ≫
    (Functor.associator (homologyFunctor C c n) F G).hom

/-- The native packaged composition is exactly the original composite edge transformation. -/
theorem leftExactHomologyEdgeCompositionNatTrans_eq :
    leftExactHomologyEdgeCompositionNatTrans c n F G = leftExactHomologyEdgeNatTrans c n (F ⋙ G) := by
  apply NatTrans.ext
  intro K
  simpa [leftExactHomologyEdgeCompositionNatTrans, leftExactHomologyEdgeNatTrans]
    using (leftExactHomologyEdge_comp c K n F G).symm

variable (H : E ⥤ B) [H.PreservesZeroMorphisms] [PreservesFiniteLimits H]

/-- The actual three-stage forward edge is independent of grouping through the native identifications. -/
theorem leftExactHomologyEdge_comp_three (K : HomologicalComplex C c) :
    leftExactHomologyEdge c ((F ⋙ G) ⋙ H) K n =
      leftExactHomologyEdge c H ((G.mapHomologicalComplex c).obj ((F.mapHomologicalComplex c).obj K)) n ≫
        H.map (leftExactHomologyEdge c G ((F.mapHomologicalComplex c).obj K) n) ≫
          H.map (G.map (leftExactHomologyEdge c F K n)) := by
  rw [leftExactHomologyEdge_comp_pointwise c K n (F ⋙ G) H,
    leftExactHomologyEdge_comp_pointwise c K n F G, H.map_comp, Category.assoc]

/-- The two actual parenthesizations have the same pointwise edge map. -/
theorem leftExactHomologyEdge_associative (K : HomologicalComplex C c) :
    leftExactHomologyEdge c ((F ⋙ G) ⋙ H) K n =
      leftExactHomologyEdge c (F ⋙ (G ⋙ H)) K n := by
  change leftExactHomologyEdge c ((F ⋙ G) ⋙ H) K n =
    leftExactHomologyEdge c ((F ⋙ G) ⋙ H) K n
  rfl

end HomologicalComplex
