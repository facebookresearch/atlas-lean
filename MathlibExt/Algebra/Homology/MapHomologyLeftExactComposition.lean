/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MapHomologyLeftExact
public import MathlibExt.Algebra.Homology.ShortComplex.MapHomologyLeftExactComposition

/-!
# Identity and composition of complex-homology edges

The actual forward edges respect the identity and composition of
zero-preserving left-exact functors. The native prolongation-composition
isomorphism supplies the source identification. All laws come from the
retained degreewise short-complex characteristics, with no homology or
cokernel preservation premise.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uE vE uI

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C] [CategoryWithHomology C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D] [CategoryWithHomology D]
  {E : Type uE} [Category.{vE} E] [HasZeroMorphisms E] [CategoryWithHomology E]
  {I : Type uI} (c : ComplexShape I) (K : HomologicalComplex C c) (n : I)

/-- The actual identity edge retains the original homology object. -/
theorem leftExactHomologyEdge_id : leftExactHomologyEdge c (𝟭 C) K n = 𝟙 (K.homology n) := by
  with_unfolding_all exact CategoryTheory.ShortComplex.leftExactHomologyEdge_id (K.sc n)

variable (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesFiniteLimits F]
  (G : D ⥤ E) [G.PreservesZeroMorphisms] [PreservesFiniteLimits G]

/-- The native prolongation comparison has the actual identity complex map as carrier. -/
theorem mapHomologicalComplexCompIso_inv_homologyMap :
    homologyMap ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).inv.app K) n =
      𝟙 (((F ⋙ G).mapHomologicalComplex c).obj K).homology n := by
  change homologyMap (𝟙 (((F ⋙ G).mapHomologicalComplex c).obj K)) n = _
  exact homologyMap_id _

/-- Two actual forward edges compose through the intermediate homology object. -/
theorem leftExactHomologyEdge_comp : leftExactHomologyEdge c (F ⋙ G) K n =
    homologyMap ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).inv.app K) n ≫
      leftExactHomologyEdge c G ((F.mapHomologicalComplex c).obj K) n ≫
        G.map (leftExactHomologyEdge c F K n) := by
  rw [mapHomologicalComplexCompIso_inv_homologyMap, Category.id_comp]
  with_unfolding_all exact
    CategoryTheory.ShortComplex.leftExactHomologyEdge_comp (K.sc n) F G

/-- The pointwise composition formula keeps the original functor image target. -/
theorem leftExactHomologyEdge_comp_pointwise : leftExactHomologyEdge c (F ⋙ G) K n =
    leftExactHomologyEdge c G ((F.mapHomologicalComplex c).obj K) n ≫
      G.map (leftExactHomologyEdge c F K n) := by
  rw [leftExactHomologyEdge_comp, mapHomologicalComplexCompIso_inv_homologyMap, Category.id_comp]

end HomologicalComplex
