/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Additivity of the native limit functor

The actual limit-map projection law proves additivity. This supplies the
native additive-functor input for the right-derived limit construction.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

universe u v w t

variable {J : Type w} [Category.{t} J]
  {C : Type u} [Category.{v} C] [Preadditive C] [HasLimitsOfShape J C]

instance limitFunctorAdditive : (lim (J := J) (C := C)).Additive where
  map_add {A B f g} := by
    change limMap (f + g) = limMap f + limMap g
    apply limit.hom_ext
    intro j
    simp only [limMap_π, Preadditive.add_comp, NatTrans.app_add, Preadditive.comp_add]

end CategoryTheory.Limits
