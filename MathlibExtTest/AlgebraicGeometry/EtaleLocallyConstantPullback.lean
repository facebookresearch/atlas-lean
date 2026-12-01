/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EtaleLocallyConstantPullback

/-! Tests for `MathlibExt.AlgebraicGeometry.EtaleLocallyConstantPullback`. -/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients
open MathlibExt.AlgebraicGeometry.EtaleCohomologyFunctoriality

namespace EtaleLocallyConstantPullbackTest

#check @pushforwardSectionsEquiv
#check @torsorPullbackSectionsEquiv
#check @torsorPullbackSectionsEquiv_act
#check @locallyConstantPushforwardIso
#check @pushforwardSectionsEquiv_locallyConstantPushforwardIso_inv
#check @locallyConstantPushforwardIso_hom_app

variable {Y X : Scheme.{0}} (α : Y ≅ X) (M : Type) [AddCommGroup M]

/-- The inverse of `locallyConstantPushforwardIso` sends a constant function to the constant
function on the base change. -/
example (U : Y.Etaleᵒᵖ) (m : M) :
    pushforwardSectionsEquiv α _ U (((locallyConstantPushforwardIso α M).inv.hom.app U).hom
      (ULift.up (LocallyConstant.const _ m))) = ULift.up (LocallyConstant.const _ m) :=
  pushforwardSectionsEquiv_locallyConstantPushforwardIso_inv α M U _

end EtaleLocallyConstantPullbackTest
