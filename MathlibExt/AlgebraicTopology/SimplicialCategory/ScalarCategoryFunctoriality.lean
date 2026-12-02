/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicTopology.SimplicialCategory.ScalarCategory
public import Mathlib.CategoryTheory.Category.Cat

/-!
# Functoriality of degreewise categories

For simplicially enriched categories, the ordinary categories obtained by evaluating Hom objects
form a diagram on the opposite simplex category. Simplicial operators preserve identities and
composition, enriched functors act naturally on this diagram, and that action preserves enriched
functor composition. The object universes may differ from the Hom universe.
-/

@[expose] public section

noncomputable section
universe u v w z
open CategoryTheory

namespace SSet

variable {C : Type v} [EnrichedCategory SSet.{u} C]
  {D : Type w} [EnrichedCategory SSet.{u} D] {E : Type z} [EnrichedCategory SSet.{u} E]

/-- For a simplicially enriched category `C` and degree `q`, the degreewise functor induced by the
identity simplex operator is the identity on `ScalarObject C q`. -/
theorem scalarOperator_id (q : SimplexCategoryᵒᵖ) :
    scalarOperator (C := C) (𝟙 q) = 𝟭 (ScalarObject C q) := by
  refine Functor.hext (F := scalarOperator (C := C) (𝟙 q))
    (G := 𝟭 (ScalarObject C q)) (fun x => rfl) ?_
  intro x y a
  apply heq_of_eq
  exact Functor.map_id_apply (x.obj ⟶[SSet.{u}] y.obj) q a

/-- For a simplicially enriched category `C` and composable simplex operators `f,g`, the induced
ordinary functor of `f ≫ g` is the composite of the functors induced by `f` and `g`. -/
theorem scalarOperator_comp {q r s : SimplexCategoryᵒᵖ} (f : q ⟶ r) (g : r ⟶ s) :
    scalarOperator (C := C) (f ≫ g) = scalarOperator (C := C) f ⋙ scalarOperator (C := C) g := by
  refine Functor.hext (F := scalarOperator (C := C) (f ≫ g))
    (G := scalarOperator (C := C) f ⋙ scalarOperator (C := C) g) (fun x => rfl) ?_
  intro x y a
  apply heq_of_eq
  exact Functor.map_comp_apply (x.obj ⟶[SSet.{u}] y.obj) f g a

/-- For a simplicially enriched category `C` and degree `q`, evaluation of the identity enriched
functor is the identity on `ScalarObject C q`. -/
theorem scalarFunctor_id (q : SimplexCategoryᵒᵖ) :
    scalarFunctor (EnrichedFunctor.id SSet.{u} C) q = 𝟭 (ScalarObject C q) := rfl

/-- For enriched functors `F : C ⟶ D`, `G : D ⟶ E` and degree `q`, the degreewise functor of their
composite is `scalarFunctor F q ⋙ scalarFunctor G q`. -/
theorem scalarFunctor_comp (F : EnrichedFunctor SSet.{u} C D) (G : EnrichedFunctor SSet.{u} D E)
    (q : SimplexCategoryᵒᵖ) : scalarFunctor (F.comp SSet.{u} G) q =
      scalarFunctor F q ⋙ scalarFunctor G q := rfl

/-- For an enriched functor `F : C ⟶ D` and simplex operator `f : q ⟶ r`, the degreewise functor
of `F` commutes with the ordinary functors induced by `f`. -/
theorem scalarFunctor_operator (F : EnrichedFunctor SSet.{u} C D)
    {q r : SimplexCategoryᵒᵖ} (f : q ⟶ r) :
    scalarOperator (C := C) f ⋙ scalarFunctor F r =
      scalarFunctor F q ⋙ scalarOperator (C := D) f := by
  refine Functor.hext (F := scalarOperator (C := C) f ⋙ scalarFunctor F r)
    (G := scalarFunctor F q ⋙ scalarOperator (C := D) f) (fun x => rfl) ?_
  intro x y a
  exact heq_of_eq (NatTrans.naturality_apply (F.map x.obj y.obj) f a)

/-- For `C : Type v` enriched over `SSet.{u}`, the diagram on the opposite simplex category whose
degree-`q` category is `ScalarObject C q`, with Hom universe `u` and object universe `v`. -/
def scalarCategoryDiagramUniverse (C : Type v) [EnrichedCategory SSet.{u} C] :
    SimplexCategoryᵒᵖ ⥤ Cat.{u, v} where
  obj q := Cat.of (ScalarObject C q)
  map f := (scalarOperator (C := C) f).toCatHom
  map_id q := by
    apply Cat.ext
    exact scalarOperator_id q
  map_comp f g := by
    apply Cat.ext
    exact scalarOperator_comp f g

/-- For enriched categories `C,D′` with object types in `Type v` and an enriched functor `F : C ⟶
D′` over `SSet.{u}`, the natural transformation between their degreewise category diagrams
induced by `F`. -/
def scalarCategoryMapUniverse {D' : Type v} [EnrichedCategory SSet.{u} D']
    (F : EnrichedFunctor SSet.{u} C D') :
    scalarCategoryDiagramUniverse C ⟶ scalarCategoryDiagramUniverse D' where
  app q := (scalarFunctor F q).toCatHom
  naturality q r f := by
    apply Cat.ext
    exact scalarFunctor_operator F f

end SSet
