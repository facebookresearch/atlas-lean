/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Author: @toskua
/-
Adapted from `SyntheticGeometry/Topos/SheafLocallyCartesianClosed.lean`
(Apache License 2.0): the reflection argument uses an arbitrary site and target category;
type-valued specializations retain an independent value universe and chosen pullbacks.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.Ideal
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Sheafification
public import MathlibExt.CategoryTheory.Comma.Over.Reflective
public import MathlibExt.CategoryTheory.LocallyCartesianClosed.Presheaf

/-!
# Local Cartesian closure of sheaf categories

A sheaf slice is reflective in its presheaf slice. Left exact sheafification makes this slice
reflector left exact, so closure of the required presheaf slice transfers to the sheaf slice.
This argument uses an arbitrary site and target category.

For `Type w`-valued sheaves, essential smallness of the indexing category in `w` supplies the
presheaf slice closure. Sheafification is a separate hypothesis: import
`Mathlib.CategoryTheory.Sites.LeftExact` to use its concrete providers.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.Sheaf

universe w v vA u uA

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

section ArbitraryTarget

variable {A : Type uA} [Category.{vA} A] [HasSheafify J A]

/-- Closure of a presheaf slice transfers to the sheaf slice when sheafification is left exact.
Only this presheaf slice needs to be closed; both Cartesian structures can be chosen arbitrarily. -/
@[instance_reducible]
noncomputable def overMonoidalClosedOfPresheaf (B : Sheaf J A)
    [CartesianMonoidalCategory (Over B)] [CartesianMonoidalCategory (Over B.obj)]
    [MonoidalClosed (Over B.obj)] : MonoidalClosed (Over B) := by
  let i : Over B ⥤ Over B.obj := Over.post (sheafToPresheaf J A)
  letI : Reflective i := Over.reflectivePost (sheafToPresheaf J A) B
  letI : Limits.PreservesFiniteLimits (reflector i) :=
    Over.preservesFiniteLimitsReflectorPost (sheafToPresheaf J A) B
  exact cartesianClosedOfReflective i

end ArbitraryTarget

variable [EssentiallySmall.{w} C] [HasSheafify J (Type w)]

/-- Slices of type-valued sheaves are Cartesian closed for any choice of finite products in the
slice, provided the indexing category is essentially small in the value universe. -/
@[instance_reducible]
noncomputable def overMonoidalClosed (B : Sheaf J (Type w))
    [CartesianMonoidalCategory (Over B)] : MonoidalClosed (Over B) := by
  letI : CartesianMonoidalCategory (Over B.obj) := Over.cartesianMonoidalCategory B.obj
  letI : MonoidalClosed (Over B.obj) := Presheaf.overMonoidalClosed B.obj
  exact overMonoidalClosedOfPresheaf J B

/-- Every map of such sheaves admits a dependent product for the caller's chosen pullbacks. -/
@[instance_reducible]
noncomputable def exponentiableMorphism {A B : Sheaf J (Type w)} (f : A ⟶ B)
    [ChosenPullbacksAlong f] : ExponentiableMorphism f := by
  letI : CartesianMonoidalCategory (Over B) := Over.cartesianMonoidalCategory B
  letI : MonoidalClosed (Over B) := overMonoidalClosed J B
  letI : ChosenPullbacksAlong (curryRightUnitorHom (Over.mk f)) :=
    ChosenPullbacksAlong.ofHasPullbacksAlong _
  exact ExponentiableMorphism.ofClosedOver f

end CategoryTheory.Sheaf
