/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.FixedObjectFreeMonadAlgebra

/-!
# Comparing simplicial categories and path-monad algebras

For `O : Type u`, a labelled simplicial category gives a path-monad algebra on its Hom family by
evaluating paths. Conversely an algebra defines identities and composition, and an algebra morphism
defines a fixed-label enriched functor. The comparison and realization functors preserve the Hom
families and their component maps.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.SimplicialEnrichment.FixedObjects.FixedObjectFree

variable {O : Type u}

/--
The comparison functor sending a labelled simplicial category to its Hom-family path-monad algebra
with path evaluation as action.
-/
def comparison : FixedObjects O ⥤ (pathMonad O).Algebra :=
  Monad.comparison (adjunction.{u} (O := O))

/--
For `C : FixedObjects O`, the underlying family of its comparison algebra is the Hom family of `C`.
-/
theorem comparison_family (C : FixedObjects O) :
    (comparison.obj C).A = (underlyingFunctor.{u} (O := O)).obj C := rfl

/--
For `f : C ⟶ D` and labels `x y : O`, the component of the comparison algebra morphism is `homMap f
x y`.
-/
theorem comparison_map {C D : FixedObjects O} (f : C ⟶ D) (x y : O) :
    (comparison.map f).f (x, y) = homMap f x y := rfl

/--
For `C : FixedObjects O` and labels `x y : O`, the comparison algebra action is the Hom map of
`evaluate C`.
-/
theorem comparison_action (C : FixedObjects O) (x y : O) :
    action (comparison.obj C) x y = homMap (evaluate C) x y := rfl

variable {A B : (pathMonad O).Algebra}

/--
For a path-monad algebra morphism `f : A ⟶ B`, the algebra actions commute with `f` and the free
functor induced by its component maps.
-/
theorem action_hom (f : A ⟶ B) (x y : O) :
    action A x y ≫ f.f (x, y) =
      homMap (FreeQuiver.map (Q := quiver A.A) (R := quiver B.A)
        (fun a b => f.f (a, b))) x y ≫ action B x y :=
  (congrArg (fun k => k (x, y)) f.h).symm

/--
For a path-monad algebra morphism `f : A ⟶ B` and label `x : O`, its component map preserves the
induced enriched identity.
-/
theorem identity_hom (f : A ⟶ B) (x : O) :
    algebraIdentity A x ≫ f.f (x, x) = algebraIdentity B x := by
  unfold algebraIdentity
  erw [Category.assoc, action_hom, ← Category.assoc]

/--
For a path-monad algebra morphism `f : A ⟶ B` and labels `x y z : O`, its component maps preserve
the induced enriched composition.
-/
theorem composition_hom (f : A ⟶ B) (x y z : O) :
    algebraComposition A x y z ≫ f.f (x, z) =
      (f.f (x, y) ⊗ₘ f.f (y, z)) ≫ algebraComposition B x y z := by
  unfold algebraComposition
  erw [Category.assoc, action_hom, ← Category.assoc, pairWord_map, Category.assoc]

/--
For a path-monad algebra morphism `f : A ⟶ B`, the fixed-label enriched functor between the induced
categories whose Hom maps are `f.f (x, y)`.
-/
def algebraMap (f : A ⟶ B) : ofAlgebra A ⟶ ofAlgebra B :=
  ofHomMaps (fun x y => f.f (x, y)) (identity_hom f) (composition_hom f)

/--
For a path-monad algebra morphism `f : A ⟶ B`, the Hom map of `algebraMap f` at `x y` equals `f.f
(x, y)`.
-/
theorem homMap_algebraMap (f : A ⟶ B) (x y : O) :
    homMap (algebraMap f) x y = f.f (x, y) := homMap_ofHomMaps _ _ _ x y

/--
The functor sending a path-monad algebra to its induced labelled simplicial category and algebra
morphisms to their enriched Hom-map functors.
-/
def realization : (pathMonad O).Algebra ⥤ FixedObjects O where
  obj A := ofAlgebra A
  map f := algebraMap f
  map_id A := by
    apply homMaps_ext
    intro x y
    rw [homMap_algebraMap, homMap_id]
    rfl
  map_comp f g := by
    apply homMaps_ext
    intro x y
    rw [homMap_algebraMap, homMap_comp, homMap_algebraMap, homMap_algebraMap]
    rfl

/--
For a path-monad algebra `A`, path evaluation in `ofAlgebra A` equals the enriched action functor
`actionMap A`.
-/
theorem evaluate_ofAlgebra (A : (pathMonad O).Algebra) :
    evaluate (ofAlgebra A) = actionMap A := by
  apply FreeQuiver.generators_ext
  intro x y
  erw [generator_evaluate, homMap_ofHomMaps]
  exact (generator_action A x y).symm

/--
For `C : FixedObjects O`, the enriched identities recovered from its comparison algebra equal the
identities of `C`.
-/
theorem comparison_identity (C : FixedObjects O) (x : O) :
    algebraIdentity (comparison.obj C) x = identityMap C x :=
  identityMap_homMap (evaluate C) x

/--
For `C : FixedObjects O`, the enriched composition recovered from its comparison algebra equals the
composition of `C`.
-/
theorem comparison_composition (C : FixedObjects O) (x y z : O) :
    algebraComposition (comparison.obj C) x y z = compositionMap C x y z :=
  pairWord_evaluate C x y z

/--
For `C : FixedObjects O`, the enriched functor from the category reconstructed from its comparison
algebra to `C`, with identity Hom maps.
-/
def originalMap (C : FixedObjects O) : ofAlgebra (comparison.obj C) ⟶ C :=
  ofHomMaps (fun x y => 𝟙 (hom C x y))
    (fun x => (Category.comp_id _).trans (comparison_identity C x))
    (fun x y z => by
      change algebraComposition (comparison.obj C) x y z = compositionMap C x y z
      exact comparison_composition C x y z)

/--
For `C : FixedObjects O`, the enriched functor from `C` to the category reconstructed from its
comparison algebra, with identity Hom maps.
-/
def originalInverse (C : FixedObjects O) : C ⟶ ofAlgebra (comparison.obj C) :=
  ofHomMaps (fun x y => 𝟙 (hom C x y))
    (fun x => (Category.comp_id _).trans (comparison_identity C x).symm)
    (fun x y z => by
      change compositionMap C x y z = algebraComposition (comparison.obj C) x y z
      exact (comparison_composition C x y z).symm)

/--
For `C : FixedObjects O` and labels `x y : O`, the Hom map of `originalMap C` is the identity on
`hom C x y`.
-/
theorem homMap_originalMap (C : FixedObjects O) (x y : O) :
    homMap (originalMap C) x y = 𝟙 (hom C x y) := homMap_ofHomMaps _ _ _ x y

/--
For `C : FixedObjects O` and labels `x y : O`, the Hom map of `originalInverse C` is the identity on
`hom C x y`.
-/
theorem homMap_originalInverse (C : FixedObjects O) (x y : O) :
    homMap (originalInverse C) x y = 𝟙 (hom C x y) := homMap_ofHomMaps _ _ _ x y

/--
For `C : FixedObjects O`, the isomorphism from its reconstructed comparison enrichment to `C`, given
in both directions by identity Hom maps.
-/
def originalIso (C : FixedObjects O) : ofAlgebra (comparison.obj C) ≅ C where
  hom := originalMap C
  inv := originalInverse C
  hom_inv_id := by
    apply homMaps_ext
    intro x y
    erw [homMap_comp, homMap_originalMap, homMap_originalInverse]
    exact Category.id_comp _
  inv_hom_id := by
    apply homMaps_ext
    intro x y
    erw [homMap_comp, homMap_originalInverse, homMap_originalMap]
    exact Category.id_comp _

end CategoryTheory.SimplicialEnrichment.FixedObjects.FixedObjectFree
