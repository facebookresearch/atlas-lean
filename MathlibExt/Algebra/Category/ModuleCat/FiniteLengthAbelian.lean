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

public import MathlibExt.Algebra.Category.ModuleCat.FiniteLengthProducts
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Preadditive.LeftExact

/-!
# The Abelian category of finite-length modules

Finite module length descends along injections and surjections. Thus the existing native
finite-length object property is stable under subobjects and quotients; native ObjectProperty
machinery supplies kernels, cokernels and the Abelian structure on its same full subcategory.

The native inclusion preserves finite limits and colimits using its kernel and cokernel
preservation. The ring is arbitrary and its universe is independent of the module carrier
universe. No field, Noetherian-ring or coefficient-flatness hypothesis is imposed.
-/

public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace ModuleCat

variable (R : Type u) [Ring R]

instance finiteLengthProperty_closedUnderSubobjects :
    (finiteLengthProperty.{u, v} R).IsClosedUnderSubobjects where
  prop_of_mono f h := h.of_injective (f := f.hom)
    ((ModuleCat.mono_iff_injective f).mp inferInstance)

instance finiteLengthProperty_closedUnderQuotients :
    (finiteLengthProperty.{u, v} R).IsClosedUnderQuotients where
  prop_of_epi f h := h.of_surjective (f := f.hom)
    ((ModuleCat.epi_iff_surjective f).mp inferInstance)

instance finiteLengthInclusion_preservesFiniteLimits :
    PreservesFiniteLimits (finiteLengthProperty.{u, v} R).ι := by
  letI : ∀ {X Y : FiniteLength.{u, v} R} (f : X ⟶ Y),
      PreservesLimit (parallelPair f 0) (finiteLengthProperty.{u, v} R).ι :=
    fun f => (finiteLengthProperty.{u, v} R).preservesKernels_ι f
  exact Functor.preservesFiniteLimits_of_preservesKernels _

instance finiteLengthInclusion_preservesFiniteColimits :
    PreservesFiniteColimits (finiteLengthProperty.{u, v} R).ι := by
  letI : ∀ {X Y : FiniteLength.{u, v} R} (f : X ⟶ Y),
      PreservesColimit (parallelPair f 0) (finiteLengthProperty.{u, v} R).ι :=
    fun f => (finiteLengthProperty.{u, v} R).preservesCokernels_ι f
  exact Functor.preservesFiniteColimits_of_preservesCokernels _

end ModuleCat
