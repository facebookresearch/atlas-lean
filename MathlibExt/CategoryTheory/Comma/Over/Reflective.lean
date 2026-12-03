/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from
`SyntheticGeometry/Topos/SheafLocallyCartesianClosed.lean`:
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: @toskua.
The reflective-slice construction is generalized to arbitrary reflective functors.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over

/-!
# Reflective slices

The functor on slices induced by a reflective functor is reflective. If the original reflector
preserves finite limits, so does the slice reflector. These constructions do not require any
limits to exist, and do not identify the object or morphism universes of the two categories.
-/

@[expose] public section

namespace CategoryTheory.Over

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]

/-- A reflective functor induces a reflective functor on slices. Its reflector first applies
the original reflector, then composes the structure map with the counit at the base. -/
noncomputable instance reflectivePost (i : D ⥤ C) [Reflective i] (X : D) :
    Reflective (Over.post (X := X) i) where
  map_surjective := (i.fullyFaithfulOfReflective.over X).map_surjective
  map_injective := (i.fullyFaithfulOfReflective.over X).map_injective
  L := Over.post (reflector i) ⋙ Over.map ((reflectorAdjunction i).counit.app X)
  adj := Over.postAdjunctionRight (reflectorAdjunction i)

/-- The slice reflector of a left exact reflective functor is left exact. -/
noncomputable instance preservesFiniteLimitsReflectorPost (i : D ⥤ C) [Reflective i]
    [Limits.PreservesFiniteLimits (reflector i)] (X : D) :
    Limits.PreservesFiniteLimits (reflector (Over.post (X := X) i)) := by
  change Limits.PreservesFiniteLimits
    (Over.post (reflector i) ⋙ Over.map ((reflectorAdjunction i).counit.app X))
  infer_instance

end CategoryTheory.Over
