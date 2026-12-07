/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Strictification.Evaluation

/-!
# Public imports of bicategory string strictification

The examples name the complete string bicategory, evaluation pseudofunctor,
and specified hom equivalence with its original inverse and both caps.
Two-cells are arbitrary, and the empty and singleton-identity paths remain distinct.
-/

open CategoryTheory CategoryTheory.Bicategory
open CategoryTheory.Bicategory.StrictificationHom
open Quiver
open scoped CategoryTheory.Prod

namespace MathlibExtTest.BicategoryStrictificationCore

universe w v u

variable {B : Type u} [instB : Bicategory.{w, v} B]

/-- The binary horizontal map retains arbitrary two-cells in both factors. -/
example (a b c : B) {f f' : a ⟶ b} {g g' : b ⟶ c}
    (η : f ⟶ f') (θ : g ⟶ g') :
    (horizontalCompFunctor a b c).map (η ×ₘ θ) =
      (η ▷ g) ≫ (f' ◁ θ) := by
  exact horizontalCompFunctor_map a b c η θ

/-- The forward component of the full triple-product comparison is the associator. -/
example (a b c d : B) (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (horizontalAssociatorNatIso a b c d).hom.app (f, (g, h)) =
      (α_ f g h).hom := by
  exact horizontalAssociatorNatIso_hom_app a b c d (f, (g, h))

example : Bicategory.{w, max u v} (Paths B) :=
  @stringBicategory B instB

example : @Bicategory.Strict (Paths B) (@stringBicategory B instB) :=
  @stringStrict B instB

example : @Pseudofunctor (Paths B) (@stringBicategory B instB) B instB :=
  @evaluationPseudofunctor B instB

example (a b : B) : HomCategory a b ≌ (a ⟶ b) :=
  homEquivalence a b

example (a b : B) :
    (homEquivalence a b).inverse = singletonFunctor a b :=
  homEquivalence_inverse a b

example (a b : B) :
    (homEquivalence a b).unitIso = unitIso a b :=
  homEquivalence_unitIso a b

example (a b : B) :
    (homEquivalence a b).counitIso = counitIso a b :=
  homEquivalence_counitIso a b

example {a b : B} {p q : HomCategory a b} (η : p ⟶ q) :
    (@evaluationPseudofunctor B instB).map₂
        (a := (a : Paths B)) (b := (b : Paths B)) η = η.hom :=
  evaluationPseudofunctor_map₂ η

example (a : B) :
    @Pseudofunctor.mapId (Paths B) (@stringBicategory B instB) B instB
        (@evaluationPseudofunctor B instB) (a : Paths B) =
      @structuralPathMapId B instB a :=
  evaluationPseudofunctor_mapId a

example {a b c : B} (p : HomCategory a b) (q : HomCategory b c) :
    @Pseudofunctor.mapComp (Paths B) (@stringBicategory B instB) B instB
        (@evaluationPseudofunctor B instB)
        (a : Paths B) (b : Paths B) (c : Paths B) p q =
      @pathEvalConcatIso B instB a b c p q :=
  evaluationPseudofunctor_mapComp p q

example (a : B) :
    (Path.nil : HomCategory a a) ≠ (𝟙 a).toPath :=
  empty_ne_singleton_identity a

end MathlibExtTest.BicategoryStrictificationCore
