/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.ScalarGroupoidCompletionUnit

/-!
# Functoriality of degreewise groupoid completion

An enriched functor between small simplicial categories induces functors between their degreewise
groupoid completions. Their arrow maps commute with simplex operators and assemble into an enriched
functor with the original object function. Completion preserves identities and composition, and its
unit is natural.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory Opposite

namespace CategoryTheory.SimplicialEnrichment.ScalarGroupoidCompletion

variable {C D E : Carrier.{u}}

/-- For an enriched functor `F : C ⟶ D` and degree `q`, the functor between their completed
degreewise categories induced by `SSet.scalarFunctor F q`. -/
def scalarMap (F : C ⟶ D) (q : SimplexCategoryᵒᵖ) : category C q ⥤ category D q :=
  FreeGroupoid.map (SSet.scalarFunctor F q)

/-- For an enriched functor `F : C ⟶ D`, degree `q` and object `x`, the completed degreewise
functor sends `vertex C q x` to `vertex D q (F.obj x)`. -/
theorem scalarMap_vertex (F : C ⟶ D) (q : SimplexCategoryᵒᵖ) (x : C) :
    (scalarMap F q).obj (vertex C q x) = vertex D q (F.obj x) := rfl

/-- For an enriched functor `F : C ⟶ D` and simplex operator `f : q ⟶ r`, the induced completed
degreewise functors commute with the completed operator functors. -/
theorem scalarMap_operator (F : C ⟶ D) {q r : SimplexCategoryᵒᵖ} (f : q ⟶ r) :
    operator C f ⋙ scalarMap F r = scalarMap F q ⋙ operator D f := by
  unfold operator scalarMap
  exact (FreeGroupoid.map_comp _ _).symm.trans
    ((congrArg FreeGroupoid.map (SSet.scalarFunctor_operator F f)).trans
      (FreeGroupoid.map_comp _ _))

/-- For an enriched functor `F : C ⟶ D` and objects `x,y`, the simplicial map between completed
Hom objects induced by its degreewise groupoid-completion functors. -/
def mapHomMap (F : C ⟶ D) (x y : C) : hom C x y ⟶ hom D (F.obj x) (F.obj y) where
  app q := ↾fun a => (scalarMap F q).map a
  naturality q r f := by
    ext a
    exact eq_of_heq (Functor.hcongr_hom (scalarMap_operator F f) a)

/-- For an enriched functor `F : C ⟶ D`, the induced enriched functor between their degreewise
groupoid completions, with object map `F.obj`. -/
def map (F : C ⟶ D) : object C ⟶ object D where
  obj := F.obj
  map := mapHomMap F
  map_id x := by
    ext q a
    exact (scalarMap F q).map_id (vertex C q x)
  map_comp x y z := by
    ext q a
    exact (scalarMap F q).map_comp a.1 a.2

/-- For an enriched functor `F : C ⟶ D` and object `x`, the completed functor sends `x` to `F.obj
x`. -/
theorem map_obj (F : C ⟶ D) (x : C) : (map F).obj x = F.obj x := rfl

/-- For an enriched functor `F`, degree `q`, objects `x,y` and completed Hom simplex `a`, the
degree-`q` Hom map of `map F` sends `a` to `(scalarMap F q).map a`. -/
theorem map_apply (F : C ⟶ D) (q : SimplexCategoryᵒᵖ) (x y : C) (a : (hom C x y).obj q) :
    ((map F).map x y).app q a = (scalarMap F q).map a := rfl

/-- For a simplicial category `C` and degree `q`, the degreewise completed image of its identity
is the identity on `category C q`. -/
theorem scalarMap_id (q : SimplexCategoryᵒᵖ) : scalarMap (𝟙 C) q = 𝟭 (category C q) := by
  exact (congrArg FreeGroupoid.map (SSet.scalarFunctor_id (C := C) q)).trans (FreeGroupoid.map_id _)

/-- For composable enriched functors `F,G` and degree `q`, `scalarMap (F ≫ G) q = scalarMap F q ⋙
scalarMap G q`. -/
theorem scalarMap_comp (F : C ⟶ D) (G : D ⟶ E) (q : SimplexCategoryᵒᵖ) :
    scalarMap (F ≫ G) q = scalarMap F q ⋙ scalarMap G q := by
  exact (congrArg FreeGroupoid.map (SSet.scalarFunctor_comp F G q)).trans
    (FreeGroupoid.map_comp _ _)

/-- For a simplicial category `C`, degreewise groupoid completion sends its identity to the
identity on `object C`. -/
theorem map_id (C : Carrier.{u}) : map (𝟙 C) = 𝟙 (object C) := by
  change @EnrichedFunctor.mk SSet.{u} inferInstance inferInstance (object C) inferInstance
    (object C) inferInstance (fun x => x) _ _ _ =
      @EnrichedFunctor.mk SSet.{u} inferInstance inferInstance (object C) inferInstance
        (object C) inferInstance (fun x => x) _ _ _
  congr 1
  funext x y
  apply NatTrans.ext
  funext q
  apply ConcreteCategory.hom_ext
  intro a
  exact eq_of_heq (Functor.hcongr_hom (scalarMap_id q) a)

/-- For composable enriched functors `F,G`, their degreewise completions satisfy `map (F ≫ G) =
map F ≫ map G`. -/
theorem map_comp (F : C ⟶ D) (G : D ⟶ E) : map (F ≫ G) = map F ≫ map G := by
  change @EnrichedFunctor.mk SSet.{u} inferInstance inferInstance (object C) inferInstance
    (object E) inferInstance (fun x => G.obj (F.obj x)) _ _ _ =
      @EnrichedFunctor.mk SSet.{u} inferInstance inferInstance (object C) inferInstance
        (object E) inferInstance (fun x => G.obj (F.obj x)) _ _ _
  congr 1
  funext x y
  apply NatTrans.ext
  funext q
  apply ConcreteCategory.hom_ext
  intro a
  exact eq_of_heq (Functor.hcongr_hom (scalarMap_comp F G q) a)

/-- The degreewise groupoid completion functor on small simplicial categories. -/
def functor : Carrier.{u} ⥤ Carrier.{u} where
  obj := object
  map := map
  map_id := map_id
  map_comp := map_comp

/-- For an enriched functor `F : C ⟶ D`, the completion unit satisfies `unit C ≫ map F = F ≫ unit
D`. -/
theorem unit_naturality (F : C ⟶ D) : unit C ≫ map F = F ≫ unit D := by
  change @EnrichedFunctor.mk SSet.{u} inferInstance inferInstance C inferInstance
    (object D) inferInstance F.obj _ _ _ =
      @EnrichedFunctor.mk SSet.{u} inferInstance inferInstance C inferInstance
        (object D) inferInstance F.obj _ _ _
  congr 1

/-- The natural transformation from the identity on small simplicial categories to degreewise
groupoid completion, with components given by the completion units. -/
def naturalUnit : 𝟭 Carrier.{u} ⟶ functor where
  app := unit
  naturality _ _ F := (unit_naturality F).symm

end CategoryTheory.SimplicialEnrichment.ScalarGroupoidCompletion
