/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.ScalarPrincipalDerivedAdjunction
public import MathlibExt.CategoryTheory.Abelian.Projective.LocalMappedAugmentationComparison

/-!
**Actual comparison from the locally mapped principal model to the canonical target.**

For $f:R\to S$ and left-regular $a,f(a)$, the original scalar complex
comparison gives a supplied projective-resolution morphism from the locally
mapped model of $E_f(R/aR)$ to the canonical model of $S/f(a)S$.
Its base map is the original full quotient isomorphism and its chain map is
the published scalar-model complex isomorphism.

This records the actual comparison needed to transfer local augmentation
exactness through a second scalar-extension functor. No output Ext isomorphism is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ProjectiveResolution

namespace ModuleCat.RegularElement

universe uR uS v

variable (R : Type uR) (S : Type uS) [Ring R] [Ring S] (f : R →+* S)

/-- **Supplied principal comparison over the full quotient isomorphism.**

For left-regular $a,f(a)$, the locally mapped model of $E_f(R/aR)$ maps
to the canonical regular principal resolution of $S/f(a)S$. Its degree-zero
augmentation equation is exactly the original full quotient projection law.
Both principal carriers use the original full lift height.

Source: derived here.
-/
def principalScalarLocalModelHomToCanonical (a : R) (ha : IsLeftRegular a)
    (hfa : IsLeftRegular (f a)) :
    Hom (localMappedResolution (principalScalarExtension.{uR, uS, v} R S f)
        (projectiveResolution.{uR, max uR uS v} R a ha)
        (principalScalarLocalDegreewiseProjective R S f a ha)
        (principalScalarLocalAugmentation_quasiIso R S f a ha hfa))
      (projectiveResolution.{uS, max uR uS v} S (f a) hfa)
      (principalScalarExtensionFullQuotientIso R S f a).hom where
  hom := (principalScalarExtensionResolutionComplexIso R S f a ha hfa).hom
  hom_f_zero_comp_π_f_zero := by
    change (principalScalarExtensionResolutionComplexIso R S f a ha hfa).hom.f 0 ≫
        (projectiveResolution.{uS, max uR uS v} S (f a) hfa).π.f 0 =
      (localMappedAugmentation (principalScalarExtension.{uR, uS, v} R S f)
        (projectiveResolution.{uR, max uR uS v} R a ha)).f 0 ≫
        ((ChainComplex.single₀ (ModuleCat.{max uR uS v} Sᵐᵒᵖ)).map
          (principalScalarExtensionFullQuotientIso R S f a).hom).f 0
    rw [ChainComplex.single₀_map_f_zero,
      principalScalarExtensionResolutionComplexIso_hom_f_zero,
      principalScalarLocalAugmentation_eq, principalScalarExtensionMappedAugmentation_f_zero]
    change (principalScalarExtensionFullRegularIso R S f).hom ≫
        cokernel.π (leftMultiplication.{uS, max uR uS v} S (f a)) =
      (principalScalarExtension R S f).map
        (cokernel.π (leftMultiplication.{uR, max uR uS v} R a)) ≫
          (principalScalarExtensionFullQuotientIso R S f a).hom
    exact (principalScalarExtensionFullQuotientIso_π R S f a).symm

/-- **Original chain map of the supplied canonical-target comparison.**

For left-regular $a,f(a)$, the supplied model comparison has precisely the
published scalar complex isomorphism as its underlying chain map.

Source: derived here.
-/
theorem principalScalarLocalModelHomToCanonical_hom (a : R)
    (ha : IsLeftRegular a) (hfa : IsLeftRegular (f a)) :
    (principalScalarLocalModelHomToCanonical.{uR, uS, v} R S f a ha hfa).hom =
      (principalScalarExtensionResolutionComplexIso R S f a ha hfa).hom := rfl

/-- **The canonical-target comparison is an actual chain isomorphism.**

The underlying chain map of the supplied comparison for $a,f(a)$ is an
isomorphism, because it is the original constructed scalar complex comparison.
This is the local comparison hypothesis used by augmentation transfer.

Source: derived here.
-/
theorem principalScalarLocalModelHomToCanonical_isIso (a : R)
    (ha : IsLeftRegular a) (hfa : IsLeftRegular (f a)) :
    IsIso (principalScalarLocalModelHomToCanonical.{uR, uS, v} R S f a ha hfa).hom := by
  rw [principalScalarLocalModelHomToCanonical_hom]
  infer_instance

end ModuleCat.RegularElement
