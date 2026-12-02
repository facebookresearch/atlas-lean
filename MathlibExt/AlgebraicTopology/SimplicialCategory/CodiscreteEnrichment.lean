/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.FixedObjects
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Codiscrete simplicial categories

For an object type `O`, the codiscrete simplicial category has the terminal simplicial set as every
Hom object. Functions on objects extend uniquely to enriched functors into it. This gives a right
adjoint to the functor that forgets the enrichment and remembers only the object type.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory

namespace CategoryTheory.SimplicialEnrichment.CodiscreteEnrichment

/-- The simplicial enrichment on an object type `O` whose Hom objects are terminal simplicial
sets. -/
@[instance_reducible]
def enrichment (O : Type u) : EnrichedCategory SSet.{u} O where
  Hom _ _ := 𝟙_ SSet.{u}
  id _ := 𝟙 _
  comp _ _ _ := (λ_ (𝟙_ SSet.{u})).hom
  id_comp _ _ := CartesianMonoidalCategory.toUnit_unique _ _
  comp_id _ _ := CartesianMonoidalCategory.toUnit_unique _ _
  assoc _ _ _ _ := CartesianMonoidalCategory.toUnit_unique _ _

/-- The codiscrete simplicial category with object type `O`. -/
def object (O : Type u) : Carrier.{u} := by
  let _ : EnrichedCategory SSet.{u} O := enrichment O
  exact SimplicialEnrichment.of O

/-- For a function `f : O ⟶ P`, the codiscrete enriched functor with object map `f` and identity
Hom maps. -/
def map {O P : Type u} (f : O ⟶ P) : object O ⟶ object P where
  obj x := f x
  map _ _ := 𝟙 _
  map_id _ := CartesianMonoidalCategory.toUnit_unique _ _
  map_comp _ _ _ := CartesianMonoidalCategory.toUnit_unique _ _

/-- The functor from object types and functions to codiscrete simplicial categories. -/
def functor : Type u ⥤ Carrier.{u} where
  obj := object
  map := map
  map_id O := by
    apply EnrichedFunctor.ext SSet.{u} (F := map (𝟙 O)) (G := 𝟙 (object O)) (fun _ => rfl)
    intro x y
    exact CartesianMonoidalCategory.toUnit_unique _ _
  map_comp f g := by
    apply EnrichedFunctor.ext SSet.{u} (F := map (f ≫ g)) (G := map f ≫ map g) (fun _ => rfl)
    intro x y
    exact CartesianMonoidalCategory.toUnit_unique _ _

/-- For a simplicial category `C`, an object type `O` and a function `f : C ⟶ O`, the enriched
functor to the codiscrete category on `O` with object map `f`. -/
def extend (C : Carrier.{u}) (O : Type u) (f : (C : Type u) ⟶ O) : C ⟶ object O where
  obj x := f x
  map x y := CartesianMonoidalCategory.toUnit (x ⟶[SSet.{u}] y)
  map_id _ := CartesianMonoidalCategory.toUnit_unique _ _
  map_comp _ _ _ := CartesianMonoidalCategory.toUnit_unique _ _

/-- For a simplicial category `C` and object type `O`, enriched functors from `C` to the
codiscrete category on `O` correspond bijectively to functions from the objects of `C` to `O`. -/
def homEquiv (C : Carrier.{u}) (O : Type u) : (C ⟶ object O) ≃ ((C : Type u) ⟶ O) where
  toFun F := ↾F.obj
  invFun := extend C O
  left_inv F := by
    apply EnrichedFunctor.ext SSet.{u} (F := extend C O (↾F.obj)) (G := F) (fun _ => rfl)
    intro x y
    exact CartesianMonoidalCategory.toUnit_unique _ _
  right_inv _ := rfl

/-- For enriched functors `F : C ⟶ D` and `G : D ⟶ object O`, the object function of `F ≫ G` is
the composite of the object function of `F` with that of `G`. -/
theorem homEquiv_source {C D : Carrier.{u}} (F : C ⟶ D) (O : Type u) (G : D ⟶ object O) :
    homEquiv C O (F ≫ G) = forgetObjects.map F ≫ homEquiv D O G := rfl

/-- For `F : C ⟶ object O` and a function `g : O ⟶ P`, the object function of `F ≫ functor.map g`
is the object function of `F` followed by `g`. -/
theorem homEquiv_target (C : Carrier.{u}) {O P : Type u} (F : C ⟶ object O) (g : O ⟶ P) :
    homEquiv C P (F ≫ functor.map g) = homEquiv C O F ≫ g := rfl

/-- Object forgetting is left adjoint to codiscrete enrichment. -/
def adjunction : forgetObjects.{u} ⊣ functor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun C O => (homEquiv C O).symm
      homEquiv_naturality_left_symm := by
        intro C D O F G
        exact homEquiv_source F O G
      homEquiv_naturality_right := by
        intro C O P f g
        apply (homEquiv C P).injective
        exact ((homEquiv_target C ((homEquiv C O).symm f) g).trans
          (congrArg (fun t => t ≫ g) ((homEquiv C O).apply_symm_apply f))).trans
            ((homEquiv C P).apply_symm_apply (f ≫ g)).symm }

/-- For every simplicial category `C` and object `x`, the codiscrete adjunction unit sends `x` to
`x`. -/
theorem unit_obj (C : Carrier.{u}) (x : C) : (adjunction.unit.app C).obj x = x := rfl

/-- For every object type `O` and `x : O`, the codiscrete adjunction counit sends `x` to `x`. -/
theorem counit_obj (O : Type u) (x : O) : adjunction.counit.app O x = x := rfl

/-- For a simplicial category `C`, forgetting the adjunction unit and then applying the counit is
the identity function on its objects. -/
theorem left_triangle (C : Carrier.{u}) :
    forgetObjects.map (adjunction.unit.app C) ≫ adjunction.counit.app (C : Type u) =
      𝟙 (C : Type u) :=
  adjunction.left_triangle_components C

/-- For an object type `O`, the adjunction unit at its codiscrete category followed by the
codiscrete image of the counit is the identity enriched functor. -/
theorem right_triangle (O : Type u) :
    adjunction.unit.app (object O) ≫ functor.map (adjunction.counit.app O) = 𝟙 (object O) :=
  adjunction.right_triangle_components O

end CategoryTheory.SimplicialEnrichment.CodiscreteEnrichment
