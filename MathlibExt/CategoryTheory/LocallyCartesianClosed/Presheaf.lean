/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Comma.Presheaf.Basic
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import MathlibExt.CategoryTheory.LocallyCartesianClosed.OfClosedOver

/-!
# Local Cartesian closure of presheaf categories

Presheaves valued in `Type w` on a category essentially small in `w` have Cartesian closed
slices, for any chosen Cartesian structure on the slice. The object and morphism universes of
the original category are independent of `w`.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.Presheaf

universe w v u

variable {C : Type u} [Category.{v} C] [EssentiallySmall.{w} C]

/-- Slices of `Type w`-valued presheaves on a category essentially small in `w` are Cartesian
closed for any chosen Cartesian structure on the slice. -/
@[instance_reducible]
noncomputable def overMonoidalClosed (B : Cᵒᵖ ⥤ Type w)
    [CartesianMonoidalCategory (Over B)] : MonoidalClosed (Over B) := by
  let e : (SmallModel.{w} C)ᵒᵖ ⥤ Type w ≌ Cᵒᵖ ⥤ Type w :=
    (equivSmallModel.{w} C).op.symm.congrLeft
  let P := e.inverse.obj B
  letI : CartesianMonoidalCategory (Over P) := Over.cartesianMonoidalCategory P
  letI : MonoidalClosed (Over P) :=
    cartesianClosedOfEquiv (overEquivPresheafCostructuredArrow P).symm
  exact cartesianClosedOfEquiv
    (show Over (e.inverse.obj B) ≌ Over B from (Over.postEquiv B e.symm).symm)

/-- For presheaves valued in `Type w` on a category essentially small in `w`, every map
`f : A ⟶ B` admits a dependent product right adjoint to the caller's chosen pullback functor
along `f`. The target slice `Over B` uses the library's Cartesian structure. -/
@[instance_reducible]
noncomputable def exponentiableMorphism {A B : Cᵒᵖ ⥤ Type w} (f : A ⟶ B)
    [ChosenPullbacksAlong f] : ExponentiableMorphism f := by
  letI : CartesianMonoidalCategory (Over B) := Over.cartesianMonoidalCategory B
  letI : MonoidalClosed (Over B) := overMonoidalClosed B
  letI : ChosenPullbacksAlong (curryRightUnitorHom (Over.mk f)) :=
    ChosenPullbacksAlong.ofHasPullbacksAlong _
  exact ExponentiableMorphism.ofClosedOver f

end CategoryTheory.Presheaf
