/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Enriched.Basic

/-!
# Categories obtained by evaluating Hom simplicial sets

For a category enriched over simplicial sets, evaluation of its Hom objects in a degree `Δ` gives an
ordinary category with the same objects. Its identities and composition are the enriched structure
maps evaluated in that degree. Simplicial operators and enriched functors induce ordinary functors
between these categories.
-/

@[expose] public section

universe u v w

open CategoryTheory MonoidalCategory

namespace SSet

/-- For a simplicially enriched category `C` and simplex degree `Δ`, an object of its degreewise
ordinary category, represented by an object of `C`. -/
structure ScalarObject (C : Type v) [EnrichedCategory SSet.{u} C]
    (Δ : SimplexCategoryᵒᵖ) where
  /-- The underlying object of the simplicially enriched category `C`. -/
  obj : C

variable {C : Type v} [EnrichedCategory SSet.{u} C]
  {D : Type w} [EnrichedCategory SSet.{u} D]

/-- For a simplicially enriched category `C` and degree `Δ`, the ordinary category whose arrows
are degree-`Δ` Hom simplices, with identities and composition given by the evaluated enriched
maps. -/
instance (Δ : SimplexCategoryᵒᵖ) : Category.{u} (ScalarObject C Δ) where
  Hom x y := (x.obj ⟶[SSet.{u}] y.obj).obj Δ
  id x := (eId SSet.{u} x.obj).app Δ PUnit.unit
  comp f g := (eComp SSet.{u} _ _ _).app Δ ⟨f, g⟩
  id_comp f := by
    exact congrArg (fun q => q.app Δ f) (e_id_comp SSet.{u} _ _)
  comp_id f := by
    exact congrArg (fun q => q.app Δ f) (e_comp_id SSet.{u} _ _)
  assoc f g h := by
    exact congrArg (fun q => q.app Δ ⟨f, g, h⟩) (e_assoc SSet.{u} _ _ _ _)

/-- For a simplicially enriched category `C` and simplex operator `θ : Δ ⟶ Δ′`, the ordinary
functor fixing object labels and applying `θ` to Hom simplices. -/
def scalarOperator {Δ Δ' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ') :
    ScalarObject C Δ ⥤ ScalarObject C Δ' where
  obj x := ⟨x.obj⟩
  map {x y} f := (x.obj ⟶[SSet.{u}] y.obj).map θ f
  map_id x := (NatTrans.naturality_apply (eId SSet.{u} x.obj) θ PUnit.unit).symm
  map_comp f g := (NatTrans.naturality_apply (eComp SSet.{u} _ _ _) θ ⟨f, g⟩).symm

/-- For an enriched functor `P : C ⟶ D` and degree `Δ`, the ordinary functor induced by its object
map and degree-`Δ` Hom maps. -/
def scalarFunctor (P : EnrichedFunctor SSet.{u} C D) (Δ : SimplexCategoryᵒᵖ) :
    ScalarObject C Δ ⥤ ScalarObject D Δ where
  obj x := ⟨P.obj x.obj⟩
  map {x y} f := (P.map x.obj y.obj).app Δ f
  map_id x := congrArg (fun q => q.app Δ PUnit.unit) (P.map_id x.obj)
  map_comp f g := congrArg (fun q => q.app Δ ⟨f, g⟩) (P.map_comp _ _ _)

end SSet
