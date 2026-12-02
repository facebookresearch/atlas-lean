/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.ScalarCofreeFunctorNaturality
import MathlibExt.AlgebraicTopology.SimplicialCategory.StrictCategory
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Degree evaluation and cofree enrichment

For a simplex degree `q`, evaluation of small simplicial categories as ordinary categories in degree
`q` has a cofree right adjoint. The adjunction identifies ordinary functors from the evaluated
category with enriched functors into the cofree enrichment. Therefore degree evaluation preserves
all small colimits.
-/

noncomputable section
universe u
open CategoryTheory

namespace CategoryTheory.SimplicialEnrichment.ScalarCategoryAdjunction

variable (q : SimplexCategoryᵒᵖ)

/-- For a simplex degree `q`, the functor from small simplicial categories to small ordinary
categories obtained by evaluating Hom objects in degree `q`. -/
def scalar : Carrier.{u} ⥤ Cat.{u, u} where
  obj C := Cat.of (SSet.ScalarObject C q)
  map F := (SSet.scalarFunctor F q).toCatHom
  map_id _C := Cat.ext (SSet.scalarFunctor_id q)
  map_comp F G := Cat.ext (SSet.scalarFunctor_comp F G q)

/-- For a simplex degree `q` and small ordinary category `E`, its cofree simplicial enrichment at
`q`, with objects those of `E`. -/
def cofreeObject (E : Cat.{u, u}) : Carrier.{u} := by
  let _ : EnrichedCategory SSet.{u} E := SSet.ScalarCofree.enrichment q E
  exact of E

/-- For a simplex degree `q` and ordinary functor `F : E ⟶ D`, the enriched functor between their
cofree enrichments obtained by applying `F` to each operator-indexed Hom component. -/
def cofreeMap {E D : Cat.{u, u}} (F : E ⟶ D) : cofreeObject q E ⟶ cofreeObject q D :=
  SSet.ScalarCofree.map (E := (E : Type u)) (D := (D : Type u)) q F.toFunctor

/-- For a simplex degree `q`, the cofree enrichment functor from small ordinary categories to
small simplicial categories. -/
def cofree : Cat.{u, u} ⥤ Carrier.{u} where
  obj := cofreeObject q
  map := cofreeMap q
  map_id E := SSet.ScalarCofree.map_id (E := (E : Type u)) q
  map_comp {E D K} F G := SSet.ScalarCofree.map_comp
    (E := (E : Type u)) (D := (D : Type u)) (K := (K : Type u)) q F.toFunctor G.toFunctor

/-- For a small simplicial category `C`, small ordinary category `E` and degree `q`, ordinary
functors from the degree-`q` category of `C` to `E` correspond bijectively to enriched
functors from `C` to the cofree enrichment of `E` at `q`. -/
def fullHomEquiv (C : Carrier.{u}) (E : Cat.{u, u}) :
    ((scalar q).obj C ⟶ E) ≃ (C ⟶ cofreeObject q E) :=
  (Cat.Hom.equivFunctor ((scalar q).obj C) E).trans
    (SSet.ScalarCofree.homEquiv (C := (C : Type u)) q (E : Type u)).symm

/-- For a simplex degree `q`, degree evaluation is left adjoint to cofree simplicial enrichment at
`q`. -/
def adjunction : scalar q ⊣ cofree q :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fullHomEquiv q
    homEquiv_naturality_left_symm := by
      intro C D E F G
      apply Cat.ext
      exact SSet.ScalarCofree.toFunctor_source
        (E := (E : Type u)) (C := (C : Type u)) (K := (D : Type u)) q F G
    homEquiv_naturality_right := by
      intro C E D F G
      exact (SSet.ScalarCofree.ofFunctor_target
        (C := (C : Type u)) (E := (E : Type u)) (D := (D : Type u)) q F.toFunctor
          G.toFunctor).symm }

/-- For every simplex degree `q`, evaluation of small simplicial categories in degree `q`
preserves small colimits. -/
instance preservesColimits : Limits.PreservesColimits (scalar q) :=
  (adjunction q).leftAdjoint_preservesColimits

end CategoryTheory.SimplicialEnrichment.ScalarCategoryAdjunction
