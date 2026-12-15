/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.UliftComposition

/-!
# Composition laws for module lifts within their carrier universe

Let R be a ring. The canonical comparison `uliftFunctorWithinIso` removes a lift that stays
within the existing carrier universe. At lift level zero it agrees with the zero-lift
comparison. Flattening two nested contained lifts and then lowering agrees with lowering
the inner lift and then the outer lift. Ring, carrier and lift universes are independent.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open CategoryTheory

namespace ModuleCat

universe ℓ t v u

universe ℓ₁ v₁ u₁

/-- Removing a lift already contained in the carrier universe, with independent ring height. -/
def uliftFunctorSelfIso (R : Type u₁) [Ring R] :
    uliftFunctor.{ℓ₁, max ℓ₁ v₁} R ≅ 𝟭 (ModuleCat.{max ℓ₁ v₁} R) :=
  uliftFunctorWithinIso.{u₁, v₁, ℓ₁} R

/-- The contained-lift comparison lowers the original coordinate. -/
theorem uliftFunctorSelfIso_hom_app_apply (R : Type u) [Ring R]
    (M : ModuleCat.{max ℓ v} R) (x : ULift.{ℓ} M) :
    ((uliftFunctorSelfIso.{ℓ, v} R).hom.app M).hom x = x.down := rfl

/-- The inverse contained-lift comparison inserts the original coordinate. -/
theorem uliftFunctorSelfIso_inv_app_apply (R : Type u) [Ring R]
    (M : ModuleCat.{max ℓ v} R) (x : M) :
    ((uliftFunctorSelfIso.{ℓ, v} R).inv.app M).hom x = ULift.up x := rfl

/-- Let R be a ring. The contained-lift comparison at zero agrees with the zero-lift comparison.

At lift level zero, the canonical `uliftFunctorWithinIso` is `uliftFunctorZeroIso`.
-/
theorem uliftFunctorWithinIso_zero (R : Type u) [Ring R] :
    uliftFunctorWithinIso.{u, v, 0} R = uliftFunctorZeroIso.{v} R := rfl

/-- Let R be a ring. Contained-lift comparisons commute with nested-lift flattening.

For a module in universe `max ℓ t v`, flattening lifts by ℓ and t and then removing the
contained lift agrees with removing the inner contained lift and then the outer lift.
-/
theorem uliftFunctorWithinIso_comp (R : Type u) [Ring R]
    (M : ModuleCat.{max ℓ t v} R) :
    (uliftFunctorCompIso.{ℓ, t, max ℓ t v} R).hom.app M ≫
        (uliftFunctorWithinIso.{u, v, max ℓ t} R).hom.app M =
      (uliftFunctor.{t, max ℓ t v} R).map
          ((uliftFunctorWithinIso.{u, max t v, ℓ} R).hom.app M) ≫
        (uliftFunctorWithinIso.{u, max ℓ v, t} R).hom.app M := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- At lift level zero the contained-lift comparison is the original zero-lift unit. -/
theorem uliftFunctorSelfIso_zero (R : Type u) [Ring R] :
    uliftFunctorSelfIso.{0, v} R = uliftFunctorZeroIso.{v} R :=
  uliftFunctorWithinIso_zero R

/-- Flattening contained lifts agrees with lowering both original coordinates. -/
theorem uliftFunctorSelfIso_comp (R : Type u) [Ring R]
    (M : ModuleCat.{max ℓ t v} R) :
    (uliftFunctorCompIso.{ℓ, t, max ℓ t v} R).hom.app M ≫
        (uliftFunctorSelfIso.{max ℓ t, v} R).hom.app M =
      (uliftFunctor.{t, max ℓ t v} R).map
          ((uliftFunctorSelfIso.{ℓ, max t v} R).hom.app M) ≫
        (uliftFunctorSelfIso.{t, max ℓ v} R).hom.app M :=
  uliftFunctorWithinIso_comp R M

end ModuleCat

end
