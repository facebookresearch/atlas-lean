/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalResolutionRingMaps
public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalResolutionFibres

/-!
# Original coefficient universes in principal resolution comparisons

Original coefficients may lie below or above the ring and in different
universes from one another. Their actual linear map is lifted to a common
height by native module equivalences. The existing chosen-resolution Ext
and Tor readers commute with that concrete lifted map. The supplied
projective resolution is retained; no resolution or functor is chosen here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat.RegularElement

universe u v w t

variable (R : Type u) [Ring R] (a : R)

/-- Different original right coefficient heights retain their actual linear map and Ext reader. -/
@[reassoc]
theorem rightExtResolutionOneIso_linearMap (ha : IsLeftRegular a)
    {M : ModuleCat.{w} Rᵐᵒᵖ} {N : ModuleCat.{t} Rᵐᵒᵖ} (g : M →ₗ[Rᵐᵒᵖ] N)
    (P : ProjectiveResolution (quotient.{u, max w t v} R a)) :
    let L := ModuleCat.uliftFunctor.{max u w t v, w} Rᵐᵒᵖ
    let L' := ModuleCat.uliftFunctor.{max u w t v, t} Rᵐᵒᵖ
    let gL : L.obj M ⟶ L'.obj N := ModuleCat.ofHom
      (ULift.moduleEquiv.symm.toLinearMap.comp (g.comp ULift.moduleEquiv.toLinearMap))
    rightExtResolutionCoefficientMap R (L.obj M) a P gL ≫
        (rightExtResolutionOneIso R (L'.obj N) a ha P).hom =
      (rightExtResolutionOneIso R (L.obj M) a ha P).hom ≫ coefficientRightCokernelMap R a gL :=
  rightExtResolutionOneIso_coefficient.{u, max w t v} R
    ((ModuleCat.uliftFunctor.{max u w t v, w} Rᵐᵒᵖ).obj M) a ha P
      (ModuleCat.ofHom
        (ULift.moduleEquiv.symm.toLinearMap.comp (g.comp ULift.moduleEquiv.toLinearMap)))

/-- Different original left coefficient heights retain their actual linear map and Ext reader. -/
@[reassoc]
theorem leftExtResolutionOneIso_linearMap (ha : IsRightRegular a)
    {M : ModuleCat.{w} R} {N : ModuleCat.{t} R} (g : M →ₗ[R] N)
    (P : ProjectiveResolution (leftQuotient.{u, max w t v} R a)) :
    let L := ModuleCat.uliftFunctor.{max u w t v, w} R
    let L' := ModuleCat.uliftFunctor.{max u w t v, t} R
    let gL : L.obj M ⟶ L'.obj N := ModuleCat.ofHom
      (ULift.moduleEquiv.symm.toLinearMap.comp (g.comp ULift.moduleEquiv.toLinearMap))
    leftExtResolutionCoefficientMap R (L.obj M) a P gL ≫
        (leftExtResolutionOneIso R (L'.obj N) a ha P).hom =
      (leftExtResolutionOneIso R (L.obj M) a ha P).hom ≫
        coefficientLeftCokernelMap R (L.obj M) a gL :=
  leftExtResolutionOneIso_coefficient.{u, max w t v} R
    ((ModuleCat.uliftFunctor.{max u w t v, w} R).obj M) a ha P
      (ModuleCat.ofHom
        (ULift.moduleEquiv.symm.toLinearMap.comp (g.comp ULift.moduleEquiv.toLinearMap)))

/-- Different original tensor coefficient heights keep the actual mapped-complex Tor reader. -/
@[reassoc]
theorem rightTorResolutionOneIso_linearMap (ha : IsLeftRegular a)
    {M : ModuleCat.{w} R} {N : ModuleCat.{t} R} (g : M →ₗ[R] N)
    (P : ProjectiveResolution (quotient.{u, max w t v} R a)) :
    let L := ModuleCat.uliftFunctor.{max u w t v, w} R
    let L' := ModuleCat.uliftFunctor.{max u w t v, t} R
    let gL : L.obj M ⟶ L'.obj N := ModuleCat.ofHom
      (ULift.moduleEquiv.symm.toLinearMap.comp (g.comp ULift.moduleEquiv.toLinearMap))
    rightTorResolutionCoefficientMap R (L.obj M) a P gL ≫
        (rightTorResolutionOneIso R (L'.obj N) a ha P).hom =
      (rightTorResolutionOneIso R (L.obj M) a ha P).hom ≫ annihilatorMap R a gL :=
  rightTorResolutionOneIso_coefficient.{u, max w t v} R
    ((ModuleCat.uliftFunctor.{max u w t v, w} R).obj M) a ha P
      (ModuleCat.ofHom
        (ULift.moduleEquiv.symm.toLinearMap.comp (g.comp ULift.moduleEquiv.toLinearMap)))

end ModuleCat.RegularElement
