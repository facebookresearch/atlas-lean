/-
Copyright (c) 2026 Tsutomu Okano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tsutomu Okano, Avocado
-/
module

import MathlibExt.Topology.Category.CGWH.Products
import MathlibExt.Topology.Category.CGWH.Reflection
import MathlibExt.Topology.Category.CompactlyGenerated.Colimits
import MathlibExt.Topology.Category.CompactlyGenerated.ClosedEmbeddingProduct

/-!
# Clients of native products and weak-Hausdorff reflection

The clients retain independent probe and carrier universes and the selected
native product, reflection unit, quotient comparison and tensor morphisms.
-/

open CategoryTheory CategoryTheory.Limits Topology MonoidalCategory

universe u v

noncomputable section

example {I : Type v} (X : I → CGWH.{u, v}) :
    IsLimit (CGWH.piFan X) :=
  CGWH.piFanIsLimit X

example {I : Type v} (X : I → CGWH.{u, v}) (x : CGWH.piObj X) :
    CGWH.piComparisonToTop X x = x :=
  CGWH.piComparisonToTop_apply X x

example {I : Type v} (X : I → CGWH.{u, v}) :
    CGWH.cgwhToTop.map (CGWH.piIsoPi X).hom ≫ CGWH.piComparisonToTop X =
      Limits.piComparison CGWH.cgwhToTop X ≫
        (TopCat.piIsoPi (fun i ↦ CGWH.cgwhToTop.obj (X i))).hom :=
  CGWH.piComparisonToTop_generic_coherence X

example (X Y : CGWH.{u, v}) :
    CGWH.prodComparisonToTop X Y ≫ TopCat.prodFst =
      CGWH.cgwhToTop.map (Limits.prod.fst : X ⨯ Y ⟶ X) :=
  CGWH.prodComparisonToTop_fst X Y

example (X Y : CGWH.{u, v}) :
    Function.Bijective (CGWH.prodComparisonToTop X Y) :=
  CGWH.prodComparisonToTop_bijective X Y

example (X Y : CGWH.{u, v}) [LocallyCompactSpace X] [T2Space X] :
    IsHomeomorph (CGWH.prodComparisonToTop X Y) :=
  CGWH.prodComparisonToTop_isHomeomorph_of_locallyCompact_left X Y

example : HasColimitsOfSize.{v, v} CompactlyGenerated.{u, v} :=
  CompactlyGenerated.instHasColimitsOfSize

-- The actual quotient reflection has its original unit and Hom adjunction.
example : CGWH.weakHausdorffification.{u, v} ⊣ CGWH.cgwhToCompactlyGenerated :=
  CGWH.weakHausdorffificationAdjunction

example (X : CompactlyGenerated.{u, v}) :
    Function.Surjective (CGWH.reflectionUnit.app X) :=
  CGWH.reflectionUnit_surjective X

example (X : CompactlyGenerated.{u, v}) :
    IsHomeomorph (CGWH.reflectionUnit.app X) ↔ UWeakHausdorffSpace.{u} X :=
  CGWH.reflectionUnit_isHomeomorph_iff X

example (X : CompactlyGenerated.{u, v}) :
    CGWH.weakHausdorffification.map (CGWH.reflectionUnit.app X) ≫
        CGWH.weakHausdorffificationAdjunction.counit.app
          (CGWH.weakHausdorffification.obj X) =
      𝟙 (CGWH.weakHausdorffification.obj X) :=
  CGWH.weakHausdorffificationAdjunction.left_triangle_components X

example (X Y : CGWH.{u, v}) (s : Setoid ↥X.toTop) (f : CGWH.quotient X s ⟶ Y) :
    CGWH.quotientHomEquiv X s Y f =
      CGWH.quotientComparisonFromTop X s ≫ CGWH.cgwhToTop.map f :=
  CGWH.quotientHomEquiv_apply X s Y f

example (X : CGWH.{u, v}) (s : Setoid ↥X.toTop) :
    IsHomeomorph (CGWH.quotientComparisonFromTop X s) ↔
      CGWH.closedEquivalenceRelation (CGWH.cgwhToCompactlyGenerated.obj X) s :=
  CGWH.quotientComparisonFromTop_isHomeomorph_iff X s

example {A B C D : CompactlyGenerated.{u, v}} (f : A ⟶ B) (g : C ⟶ D)
    (hf : IsClosedEmbedding (ConcreteCategory.hom f))
    (hg : IsClosedEmbedding (ConcreteCategory.hom g)) :
    IsClosedEmbedding (ConcreteCategory.hom (f ⊗ₘ g)) :=
  CompactlyGenerated.isClosedEmbedding_prodMap f g hf hg
