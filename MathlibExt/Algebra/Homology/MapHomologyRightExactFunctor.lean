/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MapHomologyRightExact

/-!
# Functor coherence of right-exact homology comparisons

Right-exact functors preserve the selected boundary cokernels in every
degree. The actual comparisons form a natural transformation, respect
vertical transformations and complex maps together, and compose through
the intermediate homology object with the native prolongation chart.
No cycle-kernel or homology-preservation hypothesis is imposed here.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uE vE uI

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C] [CategoryWithHomology C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D] [CategoryWithHomology D]
  {E : Type uE} [Category.{vE} E] [HasZeroMorphisms E] [CategoryWithHomology E]
  {I : Type uI} (c : ComplexShape I) (n : I)
  (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesFiniteColimits F]

/-- The actual right-exact edges form a natural transformation on all complexes. -/
def rightExactHomologyEdgeNatTrans :
    homologyFunctor C c n ⋙ F ⟶ F.mapHomologicalComplex c ⋙ homologyFunctor D c n where
  app K := rightExactHomologyEdge c F K n
  naturality {K L} φ := rightExactHomologyEdge_map_naturality c F K n L φ

@[simp]
theorem rightExactHomologyEdgeNatTrans_app (K : HomologicalComplex C c) :
    (rightExactHomologyEdgeNatTrans c n F).app K = rightExactHomologyEdge c F K n := rfl

variable (G : C ⥤ D) [G.PreservesZeroMorphisms] [PreservesFiniteColimits G] (τ : F ⟶ G)

/-- Natural transformations of right-exact functors give the genuine homology square. -/
theorem rightExactHomologyEdgeNatTrans_naturality :
    whiskerLeft (homologyFunctor C c n) τ ≫ rightExactHomologyEdgeNatTrans c n G =
      rightExactHomologyEdgeNatTrans c n F ≫
        whiskerRight (τ.mapHomologicalComplex c) (homologyFunctor D c n) := by
  apply NatTrans.ext
  intro K
  exact rightExactHomologyEdge_naturality c F K n G τ

variable (H : C ⥤ D) [H.PreservesZeroMorphisms] [PreservesFiniteColimits H] (σ : G ⟶ H)

/-- The actual squares respect vertical composition of functor transformations. -/
theorem rightExactHomologyEdge_naturality_comp (K : HomologicalComplex C c) :
    τ.app (K.homology n) ≫ σ.app (K.homology n) ≫ rightExactHomologyEdge c H K n =
      rightExactHomologyEdge c F K n ≫ homologyMap ((τ.mapHomologicalComplex c).app K) n ≫
        homologyMap ((σ.mapHomologicalComplex c).app K) n := by
  rw [rightExactHomologyEdge_naturality c G K n H σ, ← Category.assoc,
    rightExactHomologyEdge_naturality c F K n G τ, Category.assoc]

/-- A complex map and a functor transformation give one actual bivariant square. -/
theorem rightExactHomologyEdge_bivariant {K L : HomologicalComplex C c} (φ : K ⟶ L) :
    F.map (homologyMap φ n) ≫ τ.app (L.homology n) ≫ rightExactHomologyEdge c G L n =
      rightExactHomologyEdge c F K n ≫ homologyMap ((τ.mapHomologicalComplex c).app K) n ≫
        homologyMap ((G.mapHomologicalComplex c).map φ) n := by
  rw [← Category.assoc, τ.naturality, Category.assoc,
    rightExactHomologyEdge_map_naturality c G K n L φ, ← Category.assoc,
    rightExactHomologyEdge_naturality c F K n G τ, Category.assoc]

end HomologicalComplex

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C] [CategoryWithHomology C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D] [CategoryWithHomology D]
  {E : Type uE} [Category.{vE} E] [HasZeroMorphisms E] [CategoryWithHomology E]
  {I : Type uI} (c : ComplexShape I) (K : HomologicalComplex C c) (n : I)

@[simp]
theorem rightExactHomologyEdge_id : rightExactHomologyEdge c (𝟭 C) K n = 𝟙 (K.homology n) := by
  with_unfolding_all exact ShortComplex.CokernelEdge.edge_id (K.sc n)

variable (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesFiniteColimits F]
  (G : D ⥤ E) [G.PreservesZeroMorphisms] [PreservesFiniteColimits G]

/-- Two right-exact comparisons compose through the native prolongation isomorphism. -/
theorem rightExactHomologyEdge_comp : rightExactHomologyEdge c (F ⋙ G) K n =
    G.map (rightExactHomologyEdge c F K n) ≫
      rightExactHomologyEdge c G ((F.mapHomologicalComplex c).obj K) n ≫
        homologyMap ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).hom.app K) n := by
  have hi : homologyMap
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).hom.app K) n =
        𝟙 (((F ⋙ G).mapHomologicalComplex c).obj K).homology n := by
    change homologyMap (𝟙 (((F ⋙ G).mapHomologicalComplex c).obj K)) n = _
    exact homologyMap_id _
  rw [hi, Category.comp_id]
  with_unfolding_all exact ShortComplex.CokernelEdge.edge_comp (K.sc n) F G

end HomologicalComplex
