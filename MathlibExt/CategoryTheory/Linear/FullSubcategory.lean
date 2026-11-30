/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: @toskua
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Linear inference for native full-subcategory lifts

The native lift of a linear functor through an object property remains linear. The scalar
semiring and the source and target category/object/morphism universes are independent.
The native induced category and its inherited module structures are used unchanged.
-/

public section
set_option autoImplicit false

universe u₁ u₂ v₁ v₂ w

namespace CategoryTheory.ObjectProperty

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D] {R : Type w} [Semiring R]
  [CategoryTheory.Linear R C] [CategoryTheory.Linear R D]

/-- For a semiring and independent linear-category universes, native corestriction through
an object property preserves functor linearity without an extra additive hypothesis. -/
instance lift_linear (P : ObjectProperty D) (F : C ⥤ D) [F.Linear R]
    (hF : ∀ X, P (F.obj X)) : (P.lift F hF).Linear R where
  map_smul f r := by
    apply ObjectProperty.hom_ext
    change F.map (r • f) = r • F.map f
    exact F.map_smul r f

end CategoryTheory.ObjectProperty
