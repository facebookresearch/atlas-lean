/-
Copyright (c) 2026 Tsutomu Okano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tsutomu Okano, Avocado
-/
module

import MathlibExt.AlgebraicTopology.TopologicalSpace.SimplicialRealization.PointSet.SSetRealizationCompactSupport
import MathlibExt.AlgebraicTopology.TopologicalSpace.SimplicialRealization.PointSet.RealizedGeneratorCardinal
import MathlibExt.AlgebraicTopology.TopologicalSpace.SimplicialRealization.PointSet.RealizedHornHomotopy

/-!
# Clients of original compact support and realized horn contractions

The finite subcomplex, fixed regular cardinal, horn inclusion and homotopy
retain the original maps, positive dimension and universe parameters.
-/

open CategoryTheory CategoryTheory.Limits Topology
open scoped Simplicial Cardinal

universe u

noncomputable section

example (X : SSet.{u}) (K : Set (SSet.toTop.obj X)) (hK : IsCompact K) :
    ∃ (A : X.Subcomplex) (_ : SSet.Finite (A : SSet.{u})),
      K ⊆ Set.range (SSet.toTop.map A.ι) :=
  SSet.exists_finite_subcomplex_of_isCompact X K hK

example : Cardinal.IsRegular realizedGeneratorCardinal.{u} :=
  isRegular_realizedGeneratorCardinal

example (X : SSet.{u}) [X.Finite] : #(↥(SSet.toTop.obj X)) ≤ Cardinal.continuum :=
  mk_realizedFinite_le X

example (n : ℕ) (k : Fin (n + 1)) :
    #(↥(SSet.toTop.{u}.obj (SSet.horn.{u} n k))) ≤ Cardinal.continuum :=
  mk_realizedHorn_le n k

example (n : ℕ) (k : Fin (n + 1)) :
    TopCat.closedT1Embeddings (SSet.toTop.{u}.map (SSet.horn.{u} n k).ι) :=
  SSet.horn.closedT1Embeddings_toTop_map_ι n k

-- Positive dimension is the original retraction hypothesis.
example (n : ℕ) (k : Fin (n + 1)) (hn : 0 < n)
    (x : SSet.toTop.obj (SSet.horn.{u} n k)) :
    SSet.realizedHornRetract n k hn (SSet.toTop.map (SSet.horn.{u} n k).ι x) = x :=
  SSet.realizedHornRetract_ι n k hn x

example (n : ℕ) (k : Fin (n + 1)) (hn : 0 < n) :
    ContinuousMap.Homotopy (ContinuousMap.id (SSet.toTop.obj (Δ[n] : SSet.{u})))
      (((SSet.toTop.map (SSet.horn.{u} n k).ι).hom).comp
        (SSet.realizedHornRetract n k hn)) :=
  SSet.realizedHornHomotopy n k hn

example (n : ℕ) (k : Fin (n + 1)) (hn : 0 < n)
    (x : SSet.toTop.obj (Δ[n] : SSet.{u})) :
    SSet.realizedHornHomotopyMap n k hn (0, x) = x :=
  SSet.realizedHornHomotopyMap_zero n k hn x

example (n : ℕ) (k : Fin (n + 1)) (hn : 0 < n)
    (x : SSet.toTop.obj (Δ[n] : SSet.{u})) :
    SSet.realizedHornHomotopyMap n k hn (1, x) =
      SSet.toTop.map (SSet.horn.{u} n k).ι (SSet.realizedHornRetract n k hn x) :=
  SSet.realizedHornHomotopyMap_one n k hn x

example (n : ℕ) (k : Fin (n + 1)) (hn : 0 < n)
    (y : SSet.toTop.obj (SSet.horn.{u} n k)) (t : unitInterval) :
    SSet.realizedHornHomotopyMap n k hn (t, SSet.toTop.map (SSet.horn.{u} n k).ι y) =
      SSet.toTop.map (SSet.horn.{u} n k).ι y :=
  SSet.realizedHornHomotopyMap_fix n k hn y t
