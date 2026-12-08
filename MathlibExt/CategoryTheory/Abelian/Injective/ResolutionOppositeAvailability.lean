/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Injective.OpDuality

/-!
# Projective-resolution availability in the opposite category

An injective resolution of the unop of an object gives a projective
resolution of that object in the opposite category. The construction is
the existing resolution-opposite adapter, with its augmentation preserved.
Thus the opposite Cartan–Eilenberg construction needs no additional
resolution-availability hypothesis.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]

/-- Injective resolutions give projective resolutions of every opposite object. -/
instance (priority := 50) hasProjectiveResolutions_op_of_injectiveResolutions :
    HasProjectiveResolutions Cᵒᵖ where
  out X := ⟨⟨injectiveResolutionOpProj (injectiveResolution X.unop)⟩⟩

end CategoryTheory
