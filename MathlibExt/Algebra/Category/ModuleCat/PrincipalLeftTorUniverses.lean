/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.PrincipalLeftTorResolution
public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalRingMap

/-!
# Independent coefficient worlds for the first left-Tor reader

The original right coefficient may have an independent carrier height.
Its native module lift gives the same connecting-normalized left-Tor
annihilator reader. An actual right-linear map between two different
heights is lifted by the existing linear-map construction into a common
carrier, and its native derived transformation intertwines both readers.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MulOpposite

namespace ModuleCat.RegularElement

universe u v w t

variable (R : Type u) [Ring R]

/-- The same first left-Tor reader after the native lift of an original right coefficient. -/
def principalLeftTorOneIsoAt (a : R) (ha : IsRightRegular a) (M : ModuleCat.{w} Rᵐᵒᵖ) :
    let L := ModuleCat.uliftFunctor.{max u w t, w} Rᵐᵒᵖ
    (((ModuleCat.BalancedTensor.groupBifunctor R).obj (L.obj M)).leftDerived 1).obj
        (leftQuotient.{u, max w t} R a) ≅ annihilatorGroup Rᵐᵒᵖ (op a) (L.obj M) :=
  principalLeftTorOneIso.{u, max w t} R
    ((ModuleCat.uliftFunctor.{max u w t, w} Rᵐᵒᵖ).obj M) a ha

/-- A native lift of an original right-linear coefficient map retains the first left-Tor reader. -/
@[reassoc]
theorem principalLeftTorOneIsoAt_coefficient (a : R) (ha : IsRightRegular a)
    {M M' : ModuleCat.{w} Rᵐᵒᵖ} (g : M ⟶ M') :
    let L := ModuleCat.uliftFunctor.{max u w t, w} Rᵐᵒᵖ
    (NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).map (L.map g)) 1).app
        (leftQuotient.{u, max w t} R a) ≫ (principalLeftTorOneIsoAt.{u, w, t} R a ha M').hom =
      (principalLeftTorOneIsoAt.{u, w, t} R a ha M).hom ≫
        annihilatorMap Rᵐᵒᵖ (op a) (L.map g) :=
  principalLeftTorOneIso_coefficient.{u, max w t} R
    ((ModuleCat.uliftFunctor.{max u w t, w} Rᵐᵒᵖ).obj M) a ha
      ((ModuleCat.uliftFunctor.{max u w t, w} Rᵐᵒᵖ).map g)

/-- Different original coefficient heights are compared by their actual lifted linear map. -/
@[reassoc]
theorem principalLeftTorOneIsoAt_linearMap (a : R) (ha : IsRightRegular a)
    {M : ModuleCat.{w} Rᵐᵒᵖ} {M' : ModuleCat.{t} Rᵐᵒᵖ} (g : M →ₗ[Rᵐᵒᵖ] M') :
    (NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).map
        (liftedLinearMap.{u, w, t, v} Rᵐᵒᵖ g)) 1).app (leftQuotient.{u, max w t v} R a) ≫
        (principalLeftTorOneIsoAt.{u, t, max w v} R a ha M').hom =
      (principalLeftTorOneIsoAt.{u, w, max t v} R a ha M).hom ≫
        annihilatorMap Rᵐᵒᵖ (op a) (liftedLinearMap.{u, w, t, v} Rᵐᵒᵖ g) :=
  principalLeftTorOneIso_coefficient.{u, max w t v} R
    ((ModuleCat.uliftFunctor.{max u w t v, w} Rᵐᵒᵖ).obj M) a ha
      (liftedLinearMap.{u, w, t, v} Rᵐᵒᵖ g)

end ModuleCat.RegularElement
