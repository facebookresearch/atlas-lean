/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.FixedObjectLabelPushforwardFunctor
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Label pushforward is left adjoint to restriction

For an arbitrary function `a : A → O` between universe-`u` object-label types, label pushforward of
simplicial categories is left adjoint to restriction along `a`. The unit includes the source Hom
generators, the counit evaluates their presentation, and both triangle identities hold in the
fixed-label enriched categories.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory Opposite

namespace CategoryTheory.SimplicialEnrichment.FixedObjects.LabelPushforward

variable {A O : Type u} (a : A → O)

/--
For any function `a : A → O` with `A` and `O` in `Type u`, label pushforward along `a` is left
adjoint to label restriction along `a`.
-/
def adjunction : functor a ⊣ LabelRestriction.functor a :=
  Adjunction.mkOfHomEquiv {
    homEquiv := homEquiv a
    homEquiv_naturality_left_symm := by
      intro C E D F G
      change E ⟶ LabelRestriction.object a D at G
      change desc a C (F ≫ G) = map a F ≫ desc a E G
      apply (homEquiv a C D).injective
      rw [← homEquiv_symm_apply, Equiv.apply_symm_apply, homEquiv_source]
      rw [← homEquiv_symm_apply, Equiv.apply_symm_apply]
    homEquiv_naturality_right := homEquiv_target a }

/--
For `C : FixedObjects A`, the adjunction unit component is the label-pushforward map `unit a C`.
-/
theorem unit_app (C : FixedObjects A) : (adjunction a).unit.app C = unit a C := by
  change unit a C ≫ (LabelRestriction.functor a).map (𝟙 (object a C)) = unit a C
  exact (congrArg (fun k => unit a C ≫ k)
    ((LabelRestriction.functor a).map_id (object a C))).trans (Category.comp_id _)

/--
For `D : FixedObjects O`, the adjunction counit is the pushforward extension of the identity map on
its restriction along `a`.
-/
theorem counit_app (D : FixedObjects O) :
    (adjunction a).counit.app D = desc a (LabelRestriction.object a D) (𝟙 _) := rfl

/--
For `D : FixedObjects O` and labels `x y : O`, the counit Hom map composed with the presentation
generator equals the interpretation `imageMap` of the identity on the restricted target.
-/
theorem counit_generator (D : FixedObjects O) (x y : O) :
    Presentations.generator (quiver a (LabelRestriction.object a D))
      (relations a (LabelRestriction.object a D)) x y ≫
      homMap ((adjunction a).counit.app D) x y =
        imageMap a (LabelRestriction.object a D) (𝟙 _) x y :=
  generator_desc a (LabelRestriction.object a D) (𝟙 _) x y

/--
For `D : FixedObjects O` and labels `x y z : O`, the Hom maps of the adjunction counit preserve
enriched composition.
-/
theorem counit_composition (D : FixedObjects O) (x y z : O) :
    compositionMap ((functor a).obj ((LabelRestriction.functor a).obj D)) x y z ≫
      homMap ((adjunction a).counit.app D) x z =
        (homMap ((adjunction a).counit.app D) x y ⊗ₘ
          homMap ((adjunction a).counit.app D) y z) ≫ compositionMap D x y z :=
  compositionMap_homMap ((adjunction a).counit.app D) x y z

/--
For `C : FixedObjects A`, pushforward of its unit followed by the counit at its pushforward is the
identity enriched functor.
-/
theorem left_triangle (C : FixedObjects A) :
    (functor a).map (unit a C) ≫
      (adjunction a).counit.app ((functor a).obj C) = 𝟙 ((functor a).obj C) := by
  rw [← unit_app]
  exact (adjunction a).left_triangle_components C

/--
For `D : FixedObjects O`, the unit at its restriction followed by restriction of the counit is the
identity on the restricted enrichment.
-/
theorem right_triangle (D : FixedObjects O) :
    unit a ((LabelRestriction.functor a).obj D) ≫
      (LabelRestriction.functor a).map ((adjunction a).counit.app D) =
        𝟙 ((LabelRestriction.functor a).obj D) := by
  rw [← unit_app]
  exact (adjunction a).right_triangle_components D

end CategoryTheory.SimplicialEnrichment.FixedObjects.LabelPushforward
