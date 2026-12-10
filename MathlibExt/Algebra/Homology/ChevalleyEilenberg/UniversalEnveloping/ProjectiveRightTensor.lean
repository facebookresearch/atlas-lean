/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.RightTensor
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.ProjectiveResolution

/-!
# Balanced Tor from a projective Lie module

For a projective underlying `R`-Lie module, the actual enveloping CE
augmentation is a genuine projective resolution. Applying the fixed-right
balanced tensor functor computes its left-derived values. The existing
cancellation coordinates identify its mapped chain complex with the
native right-coefficient Lie complex, retaining the full signed boundary.

The right coefficient module is arbitrary and independently sized. Its
flatness or projectivity is not needed to compute the left-derived functor
in the varying left enveloping-module variable.
-/

@[expose] public section
noncomputable section

universe u v w

open CategoryTheory MulOpposite
open scoped TensorProduct ModuleCat.Algebra

namespace ChevalleyEilenberg

variable (R : Type u) [CommRing R]
  (L : Type v) [LieRing L] [LieAlgebra R L]
  (N : ModuleCat.{w} (UniversalEnvelopingAlgebra R L)ᵐᵒᵖ)

local notation "U" => UniversalEnvelopingAlgebra R L

local instance tensorProjective_additive :
    (ModuleCat.BalancedTensor.functor R U N :
      ModuleCat.{max u v} U ⥤ ModuleCat.{max u v w} R).Additive :=
  ModuleCat.BalancedTensor.additive R U N

/-- Right-coefficient Lie homology computes balanced Tor when the
underlying Lie module is projective. All coordinates and differentials
are the original native maps. -/
def rightCoefficientHomologyIsoTorOfProjective [Module.Projective R L] (n : ℕ) :
    (rightEnvelopingCoefficientComplex R L N).homology n ≅ rightEnvelopingTor R L N n :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{max u v w} R)
    (ComplexShape.down ℕ) n).mapIso (rightTensorCoefficientIso R L N).symm ≪≫
      envelopingHomologyIsoLeftDerivedOfProjective R L
        (ModuleCat.BalancedTensor.functor R U N) n

/-- The projective computation has the same data as the existing free
computation whenever the Lie module is free. -/
theorem rightCoefficientHomologyIsoTorOfProjective_eq_free
    [Module.Free R L] (n : ℕ) :
    rightCoefficientHomologyIsoTorOfProjective R L N n =
      rightCoefficientHomologyIsoTor R L N n := rfl

end ChevalleyEilenberg
