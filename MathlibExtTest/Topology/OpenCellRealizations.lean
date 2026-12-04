/-
Copyright (c) 2026 Tsutomu Okano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tsutomu Okano, Avocado
-/
module

import MathlibExt.AlgebraicTopology.TopologicalSpace.SimplicialRealization.FiniteCompact
import MathlibExt.AlgebraicTopology.TopologicalSpace.SimplicialRealization.PointSet.SSetRealizationOpenCellCover
import MathlibExt.AlgebraicTopology.TopologicalSpace.SimplicialRealization.PointSet.SSetRealizationOpenCellInjective
import MathlibExt.AlgebraicTopology.TopologicalSpace.SimplicialRealization.PointSet.SSetRealizationSubcomplexCarrier
import MathlibExt.AlgebraicTopology.TopologicalSpace.SimplicialRealization.PointSet.Subcomplex

/-!
# Clients of finite and open-cell realizations

The clients retain original nondegenerate carriers, strict interior weights,
subcomplex inclusions and their actual realization maps in every universe.
-/

open CategoryTheory CategoryTheory.Limits Topology
open scoped Simplicial

universe u

noncomputable section

example (X : SSet.{u}) [X.Finite] : CompactSpace (SSet.toTop.obj X) :=
  inferInstance

example (X : SSet.{u}) [X.Finite] : T2Space (SSet.toTop.obj X) :=
  inferInstance

example (n : ℕ) : IsOpen (SSet.realizationCellInterior.openCell n) :=
  SSet.realizationCellInterior.openCell_isOpen n

example (X : SSet.{u}) (x : SSet.toTop.obj X) :
    ∃ (n : ℕ) (s : X _⦋n⦌) (_ : s ∈ X.nonDegenerate n)
      (q : Convexity.StdSimplex ℝ (Fin (n + 1))),
      q ∈ SSet.realizationCellInterior.openCell n ∧
      SSet.toTop.map (SSet.yonedaEquiv.symm s)
        ((SimplexCategory.toTopHomeo ⦋n⦌).symm q) = x :=
  SSet.exists_nonDegenerate_interior_presentation X x

example (X : SSet.{u}) (s₁ s₂ : X.N)
    (p₁ : Convexity.StdSimplex ℝ (Fin (s₁.dim + 1)))
    (p₂ : Convexity.StdSimplex ℝ (Fin (s₂.dim + 1)))
    (h₁ : ∀ i, 0 < p₁.weights i) (h₂ : ∀ i, 0 < p₂.weights i)
    (h : SSet.sigmaToTop X ⟨s₁, p₁⟩ = SSet.sigmaToTop X ⟨s₂, p₂⟩) :
    s₁ = s₂ :=
  SSet.carrier_eq_of_sigmaToTop_eq_of_interior X s₁ s₂ p₁ p₂ h₁ h₂ h

example {X : SSet.{u}} (A : X.Subcomplex) (s : (A : SSet.{u}).N)
    (p : Convexity.StdSimplex ℝ (Fin (s.dim + 1))) :
    SSet.sigmaToTop X ⟨SSet.Subcomplex.mapCarrier A s, p⟩ =
      SSet.toTop.map A.ι (SSet.sigmaToTop (A : SSet.{u}) ⟨s, p⟩) :=
  SSet.Subcomplex.sigmaToTop_mapCarrier A s p

example {X : SSet.{u}} (A : X.Subcomplex) :
    TopCat.closedT1Embeddings (SSet.toTop.map A.ι) :=
  SSet.Subcomplex.closedT1Embeddings_toTop_map_ι A

example {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] :
    TopCat.closedT1Embeddings (SSet.toTop.map f) :=
  SSet.closedT1Embeddings_toTop_map_of_mono f

example {X Y : SSet.{u}} (f : X ⟶ Y) :
    Set.range (SSet.toTop.map f).hom =
      Set.range (SSet.toTop.map (SSet.Subcomplex.range f).ι).hom :=
  SSet.range_toTop_map_eq_range_toTop_map_range_ι f
