/-
Copyright (c) 2026 Tsutomu Okano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tsutomu Okano, Avocado
-/
module

import MathlibExt.AlgebraicTopology.TopologicalSpace.SimplicialRealization.PointSet.BoundaryProductFace

/-!
# Clients of the original realized boundary and face maps

The zero boundary, ordered one-boundary faces, compatible descent and actual
face-product witnesses use the original inclusions and comparison maps.
-/

open CategoryTheory CategoryTheory.Limits Topology
open scoped Simplicial

universe u

noncomputable section

example : Set.range (SSet.toTop.map (SSet.boundary.{u} 0).ι).hom = ∅ :=
  realizedBoundaryZero_range_empty

example : (Set.range (SSet.toTop.map (SSet.boundary.{u} 0).ι).hom)ᶜ = Set.univ :=
  realizedBoundaryZero_compl_range_univ

example :
    (coprod.inl : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0]) ≫
        SSet.boundaryOneIsoTwoPoints.inv = SSet.boundary.ι (0 : Fin 2) :=
  SSet.boundaryOneIsoTwoPoints_inl_inv

example :
    (coprod.inr : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0]) ≫
        SSet.boundaryOneIsoTwoPoints.inv = SSet.boundary.ι (1 : Fin 2) :=
  SSet.boundaryOneIsoTwoPoints_inr_inv

example {X : SSet.{u}} (faces : Fin 2 → ((Δ[0] : SSet.{u}) ⟶ X)) :
    SSet.boundary.IsCompatible faces ↔ True :=
  SSet.boundary.isCompatible_zero_iff_true faces

example {n : ℕ} {X : SSet.{u}}
    {faces : Fin (n + 2) → ((Δ[n] : SSet.{u}) ⟶ X)}
    (hf : SSet.boundary.IsCompatible faces) (j : Fin (n + 2)) :
    SSet.boundary.ι j ≫ hf.desc = faces j :=
  SSet.boundary.IsCompatible.ι_desc hf j

example (n : ℕ) :
    TopCat.closedT1Embeddings (SSet.toTop.{u}.map (SSet.boundary.{u} n).ι) :=
  SSet.boundary.closedT1Embeddings_toTop_map_ι n

example (N : ℕ) (q : SSet.toTop.obj (Δ[N] : SSet.{u}))
    (hq : q ∈ Set.range ⇑(SSet.toTop.map (SSet.boundary.{u} N).ι)) :
    ∃ (j : Fin (N + 1))
      (y : SSet.toTop.obj (SSet.stdSimplex.face (n := N) {j}ᶜ : SSet.{u})),
      SSet.toTop.map (SSet.stdSimplex.face (n := N) {j}ᶜ).ι y = q :=
  SSet.boundary.exists_face_of_mem_realizedBoundaryRange N q hq

example (N : ℕ) (q : SSet.toTop.obj (Δ[N] : SSet.{u}))
    (hq : q ∈ Set.range ⇑(SSet.toTop.map (SSet.boundary.{u} N).ι)) :
    ∃ j : Fin (N + 1), (⦋N⦌.toTopHomeo q).weights j = 0 :=
  SSet.boundary.mem_zeroCoord_of_mem_realizedBoundaryRange N q hq

-- The original point-set product cover retains its identity factor and explicit face witness.
example (n m : ℕ)
    (x : ↑(SSet.toTop.obj (SSet.boundary (n + 1)) ⨯ SSet.toTop.obj (Δ[m] : SSet.{0}))) :
    ∃ (i : Fin (n + 2))
      (p : ↑(SSet.toTop.obj (SSet.stdSimplex.face (n := n + 1) {i}ᶜ : SSet) ⨯
        SSet.toTop.obj (Δ[m] : SSet.{0}))),
      (ConcreteCategory.hom (Limits.prod.map
        (SSet.toTop.map (SSet.Subcomplex.homOfLE (SSet.face_singleton_compl_le_boundary i)))
        (𝟙 (SSet.toTop.obj (Δ[m] : SSet.{0}))))) p = x :=
  SSet.boundaryProductFace.exists_face_cover_prod n m x
