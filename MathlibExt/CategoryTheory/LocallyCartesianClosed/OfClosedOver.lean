/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`SyntheticGeometry/Topos/SheafLocallyCartesianClosed.lean`:
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: @toskua.

`Mathlib/CategoryTheory/LocallyCartesianClosed/Over.lean`:
Copyright (c) 2025 Sina Hazratpour. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sina Hazratpour.

The construction is localized to the required target slice and chosen pullbacks.
-/
module

public import Mathlib.CategoryTheory.LocallyCartesianClosed.ExponentiableMorphism
public import Mathlib.CategoryTheory.LocallyCartesianClosed.Sections

/-!
# Exponentiability from an exponential in the target slice

For `f : A ⟶ B`, the pullback functor is the composite of `toOver (Over.mk f)` and the
iterated-slice equivalence. If `Over.mk f` is an exponentiable object of `Over B`, the section
functor is a right adjoint to `toOver (Over.mk f)` and therefore supplies a dependent product
along `f`.

Only the chosen pullbacks along `f` and along the map defining sections are required. The
Cartesian structure of `Over B` can be any choice; the category and its other slices need not
be closed or have pullbacks.
-/

@[expose] public section

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] {A B : C} (f : A ⟶ B)
variable [ChosenPullbacksAlong f] [CartesianMonoidalCategory (Over B)]

/-- For any Cartesian structure on the target slice, its product-with-`f` functor followed by
the iterated-slice equivalence agrees with the caller's chosen pullback functor. -/
noncomputable def toOverIteratedSliceForwardIsoChosenPullback :
    toOver (Over.mk f) ⋙ (Over.mk f).iteratedSliceForward ≅
      ChosenPullbacksAlong.pullback f :=
  conjugateIsoEquiv
    ((Over.mk f).iteratedSliceEquiv.symm.toAdjunction.comp (forgetAdjToOver (Over.mk f)))
    (ChosenPullbacksAlong.mapPullbackAdj f)
    (eqToIso (Over.iteratedSliceBackward_forget (Over.mk f)))

namespace ExponentiableMorphism

variable [Closed (Over.mk f)]
variable [ChosenPullbacksAlong (curryRightUnitorHom (Over.mk f))]

/-- An exponential for the object `f` in the target slice, together with the pullback used to
form sections, supplies a dependent product for the caller's chosen pullback along `f`. -/
@[instance_reducible]
noncomputable def ofClosedOver : ExponentiableMorphism f := by
  letI : BraidedCategory (Over B) := .ofCartesianMonoidalCategory
  exact
    { pushforward := (Over.mk f).iteratedSliceBackward ⋙ Over.sections (Over.mk f)
      pullbackPushforwardAdj :=
        ((Over.toOverSectionsAdj (Over.mk f)).comp
          (Over.mk f).iteratedSliceEquiv.toAdjunction).ofNatIsoLeft
            (toOverIteratedSliceForwardIsoChosenPullback f) }

end ExponentiableMorphism

end CategoryTheory
