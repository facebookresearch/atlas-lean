/-
Copyright (c) 2026 Tsutomu Okano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tsutomu Okano, Avocado
-/
module

import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.LegacyTopCat.TopCatHornSequentialSmallObject
import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.LegacyTopCat.TopCatHomotopyEquivWeakHomotopy
import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.LegacyTopCat.TopCatWeakHomotopyTransfiniteClosed
import MathlibExt.AlgebraicTopology.SimplicialSet.ModelCategory.KanComplexWColimits

/-!
# Clients of topological generator smallness and weak-equivalence closure

The original generator cardinal, separate indexing universes, closed-embedding
hypotheses and stated sequential universe are retained in these clients.
-/

open CategoryTheory CategoryTheory.Limits

universe u v w

noncomputable section

example (n : ℕ) :
    TopCat.realizedBoundaryInclusions (SSet.toTop.{u}.map (SSet.boundary n).ι) :=
  TopCat.boundary_mem_realizedBoundaryInclusions n

example (n : ℕ) [NeZero n] (i : Fin (n + 1)) :
    TopCat.realizedHornInclusions (SSet.toTop.{u}.map (SSet.horn n i).ι) :=
  TopCat.horn_mem_realizedHornInclusions n i

example (n : ℕ) :
    IsCardinalPresentable.{u} (SSet.toTop.{u}.obj (SSet.boundary n) : Type u)
      (realizedGeneratorCardinal.{u}) :=
  isCardinalPresentable_realizedBoundary.{u} n

example : TopCat.realizedHornInclusions.{u}.rlp.llp =
    (MorphismProperty.transfiniteCompositionsOfShape
      (MorphismProperty.coproducts.{u} TopCat.realizedHornInclusions).pushouts
      (realizedGeneratorCardinal.{u}).ord.ToType).retracts :=
  TopCat.horn_rlp_llp_eq_cardinalOrd

example : TopCat.realizedHornInclusions.{0}.rlp.llp =
    (MorphismProperty.transfiniteCompositionsOfShape
      (MorphismProperty.coproducts.{0} TopCat.realizedHornInclusions).pushouts
      ℕ).retracts :=
  TopCat.horn_rlp_llp_eq_sequential

example {J : Type v} [Category.{w} J] [EssentiallySmall.{u} J]
    [Fact (realizedGeneratorCardinal.{u}).IsRegular]
    [IsCardinalFiltered J (realizedGeneratorCardinal.{u})]
    {F : J ⥤ TopCat.{u}} (c : Cocone F) (hc : IsColimit c)
    (hF : ∀ ⦃i j : J⦄ (f : i ⟶ j), Topology.IsClosedEmbedding (F.map f).hom)
    (n : ℕ) {j₁ j₂ : J}
    (g₁ : SSet.toTop.obj (SSet.boundary n) ⟶ F.obj j₁)
    (g₂ : SSet.toTop.obj (SSet.boundary n) ⟶ F.obj j₂)
    (h : g₁ ≫ c.ι.app j₁ = g₂ ≫ c.ι.app j₂) :
    ∃ (k : J) (a : j₁ ⟶ k) (b : j₂ ⟶ k), g₁ ≫ F.map a = g₂ ≫ F.map b :=
  realizedBoundary_stage_eq.{u, v, w} c hc hF n g₁ g₂ h

example {F : ℕ ⥤ TopCat.{u}} (c : Cocone F) (hc : IsColimit c)
    (hF : ∀ ⦃i j : ℕ⦄ (f : i ⟶ j), TopCat.closedT1Embeddings (F.map f))
    (n : SimplexCategoryᵒᵖ) (x : (TopCat.toSSet.obj c.pt).obj n) :
    ∃ j y, (TopCat.toSSet.map (c.ι.app j)).app n y = x :=
  TopCat.toSSet_stage_exists c hc hF n x

example {J : Type v} [LinearOrder J] [OrderBot J] {F : J ⥤ TopCat.{u}}
    (hF : ∀ ⦃i j : J⦄ (f : i ⟶ j), TopCat.closedT1Embeddings (F.map f)) :
    PreservesColimit F TopCat.toSSet :=
  TopCat.preservesColimit_toSSet_of_closedT1_transfinite hF

example {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) :
    TopCat.weakHomotopyEquivalences (TopCat.ofHom e.toFun) :=
  TopCat.homotopyEquiv_toFun_mem e

example {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) :
    TopCat.weakHomotopyEquivalences (TopCat.ofHom e.invFun) :=
  TopCat.homotopyEquiv_invFun_mem e

example (J : Type u) [LinearOrder J] [OrderBot J] [SuccOrder J]
    [WellFoundedLT J] [NoMaxOrder J] {X Y : TopCat.{u}} {f : X ⟶ Y}
    (hf : MorphismProperty.TransfiniteCompositionOfShape
      (TopCat.weakHomotopyEquivalences ⊓ TopCat.closedT1Embeddings) J f) :
    TopCat.weakHomotopyEquivalences f :=
  TopCat.weakHomotopyEquivalences.of_transfiniteComposition_closedT1 hf
