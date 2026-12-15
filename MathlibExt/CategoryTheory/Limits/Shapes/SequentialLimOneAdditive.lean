/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Additivity of the original Roos cokernel functor

The original tower product map is additive in its coefficient transformation.
The native cokernel projection then detects the same additivity for the
identity-minus-shift cokernel map. This installs the additive structure on the
existing sequential lim-one functor and retains its original quotient maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]
    {A B : ℕᵒᵖ ⥤ C}

/-- The actual product map is additive in the original tower coefficient. -/
theorem sequentialProductMap_add (α β : A ⟶ B) :
    sequentialProductMap (α + β) = sequentialProductMap α + sequentialProductMap β := by
  apply Pi.hom_ext
  intro n
  simp only [sequentialProductMap_π, Preadditive.add_comp, NatTrans.app_add,
    Preadditive.comp_add]

variable [HasCokernels C]

/-- The original quotient projection detects additivity of the Roos cokernel map. -/
theorem sequentialLimOneMap_add (α β : A ⟶ B) :
    sequentialLimOneMap (α + β) = sequentialLimOneMap α + sequentialLimOneMap β := by
  apply (cancel_epi (sequentialLimOneπ A)).1
  simp only [Preadditive.comp_add, sequentialLimOneπ_comp_map, sequentialProductMap_add,
    Preadditive.add_comp]

/-- The existing Roos cokernel functor carries its canonical additive structure. -/
instance sequentialLimOneFunctor_additive :
    (sequentialLimOneFunctor (C := C)).Additive where
  map_add {X Y f g} := sequentialLimOneMap_add f g

end CategoryTheory.Limits
