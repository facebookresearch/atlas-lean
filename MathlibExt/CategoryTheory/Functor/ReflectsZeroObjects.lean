/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: @toskua, Codex -/

module

public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Zero objects reflected by faithful functors

A faithful functor from a category with zero morphisms reflects zero objects in an arbitrary
category. If the image is zero, the images of its identity and zero endomorphisms agree.
Faithfulness therefore makes the source identity zero.
-/

@[expose] public section

open CategoryTheory Limits

universe u v u' v'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
variable {D : Type u'} [Category.{v'} D]

/-- A faithful functor from a category with zero morphisms reflects zero objects. -/
lemma isZero_of_obj_isZero (F : C ⥤ D) [F.Faithful] {Z : C}
    (h : IsZero (F.obj Z)) : IsZero Z := by
  rw [IsZero.iff_id_eq_zero]
  exact F.map_injective (h.eq_of_src _ _)

end CategoryTheory.Functor
