/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon
public import Mathlib.CategoryTheory.Comma.Over.Pullback

/-!
# Adjunction hom-equivalences are multiplicative

Let `L ⊣ R` be an adjunction between cartesian monoidal categories whose right adjoint `R` is
monoidal, and let `M` be a monoid object. The hom-equivalence `(L X ⟶ M) ≃ (X ⟶ R M)` is
multiplicative for the convolution monoid structures, the target being the monoid object `R M`
(`Adjunction.homEquiv_mul`, `Adjunction.homEquiv_symm_mul`).

For the adjunction `Over.map f ⊣ Over.pullback f`, the transpose of `x : U ⟶ f^* Y` is `x`
followed by the first projection of the pullback (`Over.mapPullbackAdj_homEquiv_symm_apply_left`).
Together, the group law of a pulled-back group object `f^* Y` is computed on points by that of `Y`.
-/

@[expose] public section

namespace CategoryTheory

open Limits MonObj

attribute [local instance] Functor.monObjObj

namespace Adjunction

variable {C D : Type*} [Category C] [Category D] [CartesianMonoidalCategory C]
  [CartesianMonoidalCategory D] {L : C ⥤ D} {R : D ⥤ C} [R.Monoidal] (adj : L ⊣ R)

/-- **The hom-equivalence of an adjunction with monoidal right adjoint is multiplicative.** For an
adjunction `L ⊣ R` between cartesian monoidal categories with `R` monoidal and a monoid object `M`,
the transpose of a product `a * b` of morphisms `L X ⟶ M` is the product of the transposes, in the
monoid of morphisms `X ⟶ R M`. -/
theorem homEquiv_mul {X : C} {M : D} [MonObj M] (a b : L.obj X ⟶ M) :
    adj.homEquiv X M (a * b) = adj.homEquiv X M a * adj.homEquiv X M b := by
  rw [homEquiv_unit, homEquiv_unit, homEquiv_unit, Functor.map_mul, comp_mul]

-- The inverse hom-equivalence is multiplicative too.
theorem homEquiv_symm_mul {X : C} {M : D} [MonObj M] (a b : X ⟶ R.obj M) :
    (adj.homEquiv X M).symm (a * b) =
      (adj.homEquiv X M).symm a * (adj.homEquiv X M).symm b := by
  apply (adj.homEquiv X M).injective
  rw [homEquiv_mul, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end Adjunction

-- For `Over.map f ⊣ Over.pullback f`, the transpose of `x : U ⟶ f^* Y` is `x` followed by the
-- first projection.
theorem Over.mapPullbackAdj_homEquiv_symm_apply_left {C : Type*} [Category C] [HasPullbacks C]
    {S T : C} (f : T ⟶ S) {U : Over T} {Y : Over S} (x : U ⟶ (Over.pullback f).obj Y) :
    (((Over.mapPullbackAdj f).homEquiv U Y).symm x).left = x.left ≫ pullback.fst Y.hom f := by
  rw [Adjunction.homEquiv_counit, Over.mapPullbackAdj_counit_app, Over.comp_left,
    Over.map_map_left]
  rfl

end CategoryTheory
