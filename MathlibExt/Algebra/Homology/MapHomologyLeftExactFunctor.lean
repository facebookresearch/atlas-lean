/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MapHomologyLeftExactComposition

/-!
# Functorial left-exact homology edges

The actual forward edge is a natural transformation between homology
after the native prolongation and the functor image of homology. Its
squares respect natural transformations of left-exact functors and
their vertical composition. The complex-map and functor-map variables
also give a genuine bivariant square.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uI

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C] [CategoryWithHomology C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D] [CategoryWithHomology D]
  {I : Type uI} (c : ComplexShape I) (n : I)
  (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesFiniteLimits F]

/-- Actual complex-map naturality packages the forward edge as a natural transformation. -/
def leftExactHomologyEdgeNatTrans :
    F.mapHomologicalComplex c ⋙ homologyFunctor D c n ⟶ homologyFunctor C c n ⋙ F where
  app K := leftExactHomologyEdge c F K n
  naturality {K L} f := leftExactHomologyEdge_map_naturality c F K n L f

/-- The natural transformation retains the original degreewise forward map. -/
@[simp]
theorem leftExactHomologyEdgeNatTrans_app (K : HomologicalComplex C c) :
    (leftExactHomologyEdgeNatTrans c n F).app K = leftExactHomologyEdge c F K n := rfl

variable (G : C ⥤ D) [G.PreservesZeroMorphisms] [PreservesFiniteLimits G]
  (τ : F ⟶ G)

/-- The actual edge transformations give the square of a natural transformation of functors. -/
theorem leftExactHomologyEdgeNatTrans_naturality :
    whiskerRight (τ.mapHomologicalComplex c) (homologyFunctor D c n) ≫
        leftExactHomologyEdgeNatTrans c n G =
      leftExactHomologyEdgeNatTrans c n F ≫ whiskerLeft (homologyFunctor C c n) τ := by
  apply NatTrans.ext
  intro K
  exact leftExactHomologyEdge_naturality c F K n G τ

variable (H : C ⥤ D) [H.PreservesZeroMorphisms] [PreservesFiniteLimits H]
  (σ : G ⟶ H)

/-- The actual forward square respects vertical composition of natural transformations. -/
theorem leftExactHomologyEdge_naturality_comp (K : HomologicalComplex C c) :
    homologyMap ((τ.mapHomologicalComplex c).app K) n ≫
        homologyMap ((σ.mapHomologicalComplex c).app K) n ≫ leftExactHomologyEdge c H K n =
      leftExactHomologyEdge c F K n ≫ τ.app (K.homology n) ≫ σ.app (K.homology n) := by
  rw [leftExactHomologyEdge_naturality c G K n H σ,
    ← Category.assoc, leftExactHomologyEdge_naturality c F K n G τ, Category.assoc]

/-- A complex map and a functor transformation give the actual bivariant forward-edge square. -/
theorem leftExactHomologyEdge_bivariant {K L : HomologicalComplex C c} (f : K ⟶ L) :
    homologyMap ((F.mapHomologicalComplex c).map f) n ≫
        homologyMap ((τ.mapHomologicalComplex c).app L) n ≫ leftExactHomologyEdge c G L n =
      leftExactHomologyEdge c F K n ≫ τ.app (K.homology n) ≫ G.map (homologyMap f n) := by
  rw [leftExactHomologyEdge_naturality c F L n G τ,
    ← Category.assoc, leftExactHomologyEdge_map_naturality c F K n L f,
    Category.assoc, τ.naturality]

end HomologicalComplex
