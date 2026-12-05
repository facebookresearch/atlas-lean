/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.OriginalWithTopComparison
public import MathlibExt.CategoryTheory.Limits.OriginalWithTopContinuity

/-!
# Comparisons on strict predecessor cocones

A comparison of reindexed diagrams restricts to the actual cocones at each
strict predecessor interval. The descender produced by an original strict
colimit witness is the component at that stage. The old strict limits and
the new top use distinct original witnesses.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits

namespace CategoryTheory.TransfiniteCompositionOfShape.OriginalWithTop

universe u v w

variable {O : Type w} [LinearOrder O] {C : Type u} [Category.{v} C]
  {F G : WithTop O ⥤ C} (η : F ⟶ G)

/-- Restrict a comparison to the actual strict predecessor cocones of both diagrams. -/
def strictComparison (j : WithTop O) :
    (Set.principalSegIio j).cocone F ⟶
      (Cocone.precompose (Functor.whiskerLeft (Set.principalSegIio j).monotone.functor η)).obj
        ((Set.principalSegIio j).cocone G) where
  hom := η.app j
  w i := η.naturality (homOfLE i.2.le : i.1 ⟶ j)

/-- The two literal strict predecessor legs give the same map into the larger stage. -/
theorem strictComparison_leg (j : WithTop O) (i : Set.Iio j) :
    ((Set.principalSegIio j).cocone F).ι.app i ≫ (strictComparison η j).hom =
      η.app i.1 ≫ ((Set.principalSegIio j).cocone G).ι.app i :=
  (strictComparison η j).w i

/-- The colimit descender at the strict predecessor interval is the original component. -/
theorem strictComparison_desc (j : WithTop O)
    (h : IsColimit ((Set.principalSegIio j).cocone F)) :
    h.desc ((Cocone.precompose (Functor.whiskerLeft (Set.principalSegIio j).monotone.functor η)).obj
      ((Set.principalSegIio j).cocone G)) = η.app j := by
  apply h.hom_ext
  intro i
  exact (h.fac _ i).trans (strictComparison_leg η j i).symm

variable {H : O ⥤ C} (s : Cocone H) (hF : F = diagram s)

/-- A reindexed old strict predecessor cocone retains the original old limit witness. -/
def reindexedStrictOld (j : O) (hj : IsColimit ((Set.principalSegIio j).cocone H)) :
    IsColimit ((Set.principalSegIio (j : WithTop O)).cocone F) :=
  hF.symm ▸ strictOldIsColimit s j hj

/-- A reindexed strict predecessor cocone at the added top uses the supplied original colimit. -/
def reindexedStrictTop (hs : IsColimit s) :
    IsColimit ((Set.principalSegIio (⊤ : WithTop O)).cocone F) :=
  hF.symm ▸ strictTopIsColimit s hs

end CategoryTheory.TransfiniteCompositionOfShape.OriginalWithTop
