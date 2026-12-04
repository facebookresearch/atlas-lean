/-
Copyright (c) 2026 Tsutomu Okano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tsutomu Okano, Avocado
-/
module

import MathlibExt.Topology.Category.TopCat.Embedding.ClosedT1EmbeddingCoproducts
import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.CGWHClosedCellTransfinite
import MathlibExt.AlgebraicTopology.TopologicalSpace.SimplicialRealization.PointSet.SSetRealizationColimitPresentation

/-!
# Clients of closed-cell and realization presentations

The original relative T1 condition, labeled coproducts, continuous ordinal
chains and nondegenerate-simplex realization maps are retained.
-/

open CategoryTheory CategoryTheory.Limits Topology
open scoped Simplicial

universe u v w

noncomputable section

example {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsClosedT1Embedding f) (y : Y) (hy : y ∉ Set.range f) :
    IsClosed ({y} : Set Y) :=
  hf.isClosed_singleton_of_notMem_range y hy

example {X₁ X₂ X₃ X₄ : TopCat.{u}} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃}
    {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄} (sq : IsPushout t l r b)
    (ht : IsClosedEmbedding (ConcreteCategory.hom t)) :
    IsClosedEmbedding (ConcreteCategory.hom b) :=
  TopCat.isClosedEmbedding_of_isPushout sq ht

example {ι : Type w} {α β : ι → Type u} [∀ i, TopologicalSpace (α i)]
    [∀ i, TopologicalSpace (β i)] {f : ∀ i, α i → β i}
    (hf : ∀ i, IsClosedT1Embedding (f i)) :
    IsClosedT1Embedding (Sigma.map (fun i : ι ↦ i) f) :=
  IsClosedT1Embedding.sigmaMap hf

-- Original continuous chains keep their entire ordinal and successor hypotheses.
example {J : Type v} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
    (F : J ⥤ CGWH.{u, v}) [F.IsWellOrderContinuous]
    (hSucc : ∀ (a : J) (_ha : ¬ IsMax a), Function.Injective
      (CGWH.cgwhToCompactlyGenerated.map (F.map (homOfLE (Order.le_succ a)))).hom)
    (a : J) :
    colimit.ι (F ⋙ CGWH.cgwhToCompactlyGenerated) a ≫
        (CGWH.transfiniteColimitComparisonIso F hSucc).hom =
      CGWH.cgwhToCompactlyGenerated.map (colimit.ι F a) :=
  CGWH.transfiniteColimitComparisonIso_hom_ι F hSucc a

example {J : Type v} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
    (F : J ⥤ CGWH.{u, v}) [F.IsWellOrderContinuous]
    (hSucc : ∀ (a : J) (_ha : ¬ IsMax a), Function.Injective
      (CGWH.cgwhToCompactlyGenerated.map (F.map (homOfLE (Order.le_succ a)))).hom)
    (a : J) :
    Function.Injective (CGWH.cgwhToCompactlyGenerated.map (colimit.ι F a)).hom :=
  CGWH.transfiniteColimit_ι_injective F hSucc a

example {J : Type v} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
    {X Y : CGWH.{u, v}} {f : X ⟶ Y} (c : TransfiniteCompositionOfShape J f)
    (hSucc : ∀ (a : J) (_ha : ¬ IsMax a), Function.Injective
      (CGWH.cgwhToCompactlyGenerated.map (c.F.map (homOfLE (Order.le_succ a)))).hom) :
    (c.mapCgwhToCompactlyGeneratedOfInjective hSucc).F =
      c.F ⋙ CGWH.cgwhToCompactlyGenerated :=
  c.mapCgwhToCompactlyGeneratedOfInjective_F hSucc

-- Every original simplicial set has the stated realization quotient map.
example (X : SSet.{v}) : IsQuotientMap (SSet.sigmaToTop X) :=
  SSet.isQuotientMap_sigmaToTop X

example (X : SSet.{v}) (x : SSet.toTop.obj X) :
    ∃ p : Σ s : X.N, Convexity.StdSimplex ℝ (Fin (s.dim + 1)),
      SSet.sigmaToTop X p = x :=
  SSet.surjective_sigmaToTop X x

example (X : SSet.{v})
    (p p' : Σ s : X.N, Convexity.StdSimplex ℝ (Fin (s.dim + 1)))
    (h : SSet.sigmaToTop X p = SSet.sigmaToTop X p') :
    Relation.EqvGen
      (SSet.realizationColimitPresentation.realizedTautologicalDiagram X).ColimitTypeRel
      ⟨SSet.realizationColimitPresentation.sigmaPresentObj X p.1,
        SSet.realizationColimitPresentation.sigmaPresentPoint X p⟩
      ⟨SSet.realizationColimitPresentation.sigmaPresentObj X p'.1,
        SSet.realizationColimitPresentation.sigmaPresentPoint X p'⟩ :=
  SSet.realizationColimitPresentation.sigmaToTop_eq_to_eqvGen_colimitTypeRel X p p' h
