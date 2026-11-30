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
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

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
  let P : MorphismProperty Scheme.{u} := @AlgebraicGeometry.Etale.{u}
  let Q : MorphismProperty Scheme.{u} := ⊤
  change P.Over Q Y ⥤ P.Over Q X
  exact MorphismProperty.Over.pullback (T := Scheme.{u}) P Q f

/-- For a scheme X, base change along id_X is naturally isomorphic
to the identity functor of Etale(X). On an étale X-scheme U, the comparison
is the canonical identification U ×_X X ≅ U. -/
def smallEtaleBaseChangeId (X : Scheme.{u}) :
    smallEtaleBaseChange (𝟙 X) ≅ 𝟭 X.Etale := by
  let P : MorphismProperty Scheme.{u} := @AlgebraicGeometry.Etale.{u}
  let Q : MorphismProperty Scheme.{u} := ⊤
  refine NatIso.ofComponents (fun U => ?_) ?_
  · change (MorphismProperty.Over.pullback (T := Scheme.{u}) P Q (𝟙 X)).obj U ≅ U
    let p : pullback U.hom (𝟙 X) ⟶ U.left := pullback.fst U.hom (𝟙 X)
    have hp : IsIso p :=
      (IsPullback.of_hasPullback U.hom (𝟙 X)).isIso_fst_of_isIso
    let e : pullback U.hom (𝟙 X) ≅ U.left := @asIso (Scheme.{u}) _ _ _ p hp
    have he : e.hom = pullback.fst U.hom (𝟙 X) := rfl
    refine MorphismProperty.Over.isoMk (P := P) (Q := Q) e ?_
    change e.hom ≫ U.hom = pullback.snd U.hom (𝟙 X)
    rw [he]
    simpa only [Category.comp_id] using pullback.condition (f := U.hom) (g := 𝟙 X)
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
  let P : MorphismProperty Scheme.{u} := @AlgebraicGeometry.Etale.{u}
  let Q : MorphismProperty Scheme.{u} := ⊤
  change MorphismProperty.Over.pullback (T := Scheme.{u}) P Q (f ≫ g) ≅
    MorphismProperty.Over.pullback (T := Scheme.{u}) P Q g ⋙
      MorphismProperty.Over.pullback (T := Scheme.{u}) P Q f
  exact MorphismProperty.Over.pullbackComp (T := Scheme.{u}) (P := P) (Q := Q) f g

/-- For every morphism f : X → Y of schemes in universe u,
the functor Etale(Y) → Etale(X), U ↦ U ×_Y X, preserves finite limits.
Thus terminal étale objects and finite fiber-product diagrams are preserved. -/
theorem smallEtaleBaseChange_preservesFiniteLimits {X Y : Scheme.{u}} (f : X ⟶ Y) :
    PreservesFiniteLimits (smallEtaleBaseChange f) := by
  let P : MorphismProperty Scheme.{u} := @AlgebraicGeometry.Etale.{u}
  let Q : MorphismProperty Scheme.{u} := ⊤
  let F : Y.Etale ⥤ CategoryTheory.Over Y := Scheme.Etale.forget Y
  let G : X.Etale ⥤ CategoryTheory.Over X := Scheme.Etale.forget X
  let K : CategoryTheory.Over Y ⥤ CategoryTheory.Over X := CategoryTheory.Over.pullback f
  letI : K.IsRightAdjoint := (CategoryTheory.Over.mapPullbackAdj f).isRightAdjoint
  letI : PreservesFiniteLimits (F ⋙ K) := by infer_instance
  let e : smallEtaleBaseChange f ⋙ G ≅ F ⋙ K :=
    MorphismProperty.Over.pullbackCompForgetIso (T := Scheme.{u}) (P := P) (Q := Q) f
  letI : PreservesFiniteLimits (smallEtaleBaseChange f ⋙ G) :=
    preservesFiniteLimits_of_natIso e.symm
  exact preservesFiniteLimits_of_reflects_of_preserves (smallEtaleBaseChange f) G

end AlgebraicGeometry.Scheme.DerivedSections
