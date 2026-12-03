/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Author: @toskua
/-
Adapted from `SyntheticGeometry/Topos/SheafLocallyCartesianClosed.lean`
(Apache License 2.0): small and successor-universe cases are replaced by essential smallness
in an independently chosen value universe, using Mathlib's functor-to-types closed structure.
-/
module

public import Mathlib.CategoryTheory.Comma.Presheaf.Basic
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import MathlibExt.CategoryTheory.Comma.Over.Equivalence
public import MathlibExt.CategoryTheory.LocallyCartesianClosed.OfClosedOver

/-!
# Local Cartesian closure of presheaf categories

Presheaves valued in `Type w` on a category essentially small in `w` have Cartesian closed
slices. The proof passes to a small model and identifies a slice with presheaves on its category
of elements. This preserves independent object and morphism universes of the original category,
and permits any choice of finite products in the target slice.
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
    Functor.asEquivalence
      ((Functor.whiskeringLeft _ _ _).obj (equivSmallModel.{w} C).op.functor)
  let P := e.inverse.obj B
  letI : CartesianMonoidalCategory (Over P) := Over.cartesianMonoidalCategory P
  letI : MonoidalClosed (Over P) :=
    cartesianClosedOfEquiv (overEquivPresheafCostructuredArrow P).symm
  exact cartesianClosedOfEquiv (e.over B)

/-- Every map of such presheaves admits a dependent product for the caller's chosen pullbacks. -/
@[instance_reducible]
noncomputable def exponentiableMorphism {A B : Cᵒᵖ ⥤ Type w} (f : A ⟶ B)
    [ChosenPullbacksAlong f] : ExponentiableMorphism f := by
  letI : CartesianMonoidalCategory (Over B) := Over.cartesianMonoidalCategory B
  letI : MonoidalClosed (Over B) := overMonoidalClosed B
  letI : ChosenPullbacksAlong (curryRightUnitorHom (Over.mk f)) :=
    ChosenPullbacksAlong.ofHasPullbacksAlong _
  exact ExponentiableMorphism.ofClosedOver f

end CategoryTheory.Presheaf
