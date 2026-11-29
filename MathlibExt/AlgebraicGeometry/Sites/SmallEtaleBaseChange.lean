/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua, Avocado
module
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Sites.Etale

/-!
# Base change of small étale sites

For a morphism f : X → Y of schemes in universe u, base change gives
G_f : Etale(Y) → Etale(X), sending U → Y to U ×_Y X → X.
This functor preserves finite limits. It has the canonical comparisons
G_id ≅ id and G_(g∘f) ≅ G_f ∘ G_g, which identify the corresponding
single and iterated fiber products.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
universe u

namespace AlgebraicGeometry.Scheme.DerivedSections

/-- For a morphism f : X → Y of schemes in universe u, this is the
functor Etale(Y) → Etale(X) sending an étale Y-scheme U to U ×_Y X,
and sending an étale-over-Y morphism to its base change. -/
abbrev smallEtaleBaseChange {X Y : Scheme.{u}} (f : X ⟶ Y) : Y.Etale ⥤ X.Etale := by
  change MorphismProperty.Over (@AlgebraicGeometry.Etale.{u}) ⊤ Y ⥤
    MorphismProperty.Over (@AlgebraicGeometry.Etale.{u}) ⊤ X
  exact MorphismProperty.Over.pullback (@AlgebraicGeometry.Etale.{u}) ⊤ f

/-- For a scheme X, base change along id_X is naturally isomorphic
to the identity functor of Etale(X). On an étale X-scheme U, the comparison
is the canonical identification U ×_X X ≅ U. -/
def smallEtaleBaseChangeId (X : Scheme.{u}) :
    smallEtaleBaseChange (𝟙 X) ≅ 𝟭 X.Etale := by
  refine NatIso.ofComponents (fun U => ?_) ?_
  · change (MorphismProperty.Over.pullback (@AlgebraicGeometry.Etale.{u}) ⊤
      (𝟙 X)).obj U ≅ U
    exact MorphismProperty.Over.isoMk (asIso (pullback.fst U.hom (𝟙 X)))
      (by simpa only [asIso_hom, Category.comp_id] using pullback.condition U.hom (𝟙 X))
  · intro U V g
    apply MorphismProperty.Over.Hom.ext
    change pullback.lift (pullback.fst U.hom (𝟙 X) ≫ g.left)
        (pullback.snd U.hom (𝟙 X)) (by simp [pullback.condition]) ≫
        pullback.fst V.hom (𝟙 X) = pullback.fst U.hom (𝟙 X) ≫ g.left
    exact pullback.lift_fst _ _ _

/-- For scheme morphisms f : X → Y and g : Y → Z, base change
along g ∘ f is naturally isomorphic to first base changing along g
and then along f. On U ∈ Etale(Z), this identifies
U ×_Z X with (U ×_Z Y) ×_Y X. -/
def smallEtaleBaseChangeComp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    smallEtaleBaseChange (f ≫ g) ≅ smallEtaleBaseChange g ⋙ smallEtaleBaseChange f := by
  change MorphismProperty.Over.pullback (@AlgebraicGeometry.Etale.{u}) ⊤ (f ≫ g) ≅
    MorphismProperty.Over.pullback (@AlgebraicGeometry.Etale.{u}) ⊤ g ⋙
      MorphismProperty.Over.pullback (@AlgebraicGeometry.Etale.{u}) ⊤ f
  exact MorphismProperty.Over.pullbackComp
    (P := @AlgebraicGeometry.Etale.{u}) (Q := ⊤) f g

/-- For every morphism f : X → Y of schemes in universe u,
the functor Etale(Y) → Etale(X), U ↦ U ×_Y X, preserves finite limits.
Thus terminal étale objects and finite fiber-product diagrams are preserved. -/
theorem smallEtaleBaseChange_preservesFiniteLimits {X Y : Scheme.{u}} (f : X ⟶ Y) :
    PreservesFiniteLimits (smallEtaleBaseChange f) := by
  change PreservesFiniteLimits
    (MorphismProperty.Over.pullback (@AlgebraicGeometry.Etale.{u}) ⊤ f)
  infer_instance

end AlgebraicGeometry.Scheme.DerivedSections
