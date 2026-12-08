/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialMilnorAmplitudeMaps
public import MathlibExt.Algebra.Homology.SequentialHolimMilnorCoefficients

/-!
# Coefficient maps on the top Milnor obstruction

An exact additive functor F preserves a uniform upper bound on stage
cohomology. The coefficient Milnor square identifies its map on
R¹lim H^a(K_n) with its map on H^(a+1)(holim K) under the top isomorphisms.

If F preserves the product ∏_n H^a(K_n), the top coefficient comparison
is an isomorphism. It then transports vanishing of the top obstruction
and the sharp homotopy-limit upper bound.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SequentialMilnorAmplitudeCoefficients

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [EnoughInjectives D]
  [HasCountableProducts D] [CountableAB4Star D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits
local instance : HasLimitsOfShape ℕᵒᵖ D := AbelianCountable.hasSequentialLimits
local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := CategoryTheory.InverseTower.enoughInjectives_inverseTower
local instance : EnoughInjectives (ℕᵒᵖ ⥤ D) := CategoryTheory.InverseTower.enoughInjectives_inverseTower

open SequentialMilnorAmplitude

theorem mapped_stage_bound {K : ℕᵒᵖ ⥤ CochainComplex C ℤ} {a : ℤ} (hK : StageLE K a) :
    StageLE (SequentialHolimMilnorCoefficients.mapped F K) a := by
  intro n q hq
  exact (Iso.isZero_iff (NativeCoefficientHomology.iso F (K.obj (op n)) q)).mp
    (F.map_isZero (hK n q hq))

/-- The top Milnor isomorphism commutes with exact coefficient change. -/
@[reassoc]
theorem topIso_coefficient {K : ℕᵒᵖ ⥤ CochainComplex C ℤ} {a : ℤ} (hK : StageLE K a) :
    SequentialHolimMilnorCoefficients.left F K a ≫
        (topIso (SequentialHolimMilnorCoefficients.mapped F K) a (mapped_stage_bound F hK)).hom =
      F.map (topIso K a hK).hom ≫ SequentialHolimMilnorCoefficients.middle F K (a + 1) :=
  SequentialHolimMilnorCoefficients.injection_naturality F K a (a + 1) (by omega)

section PreservedTopProduct

variable {K : ℕᵒᵖ ⥤ CochainComplex C ℤ} {a : ℤ}
  [PreservesLimit (Discrete.functor (fun n : ℕ => (K.obj (op n)).homology a)) F]

/-- The coefficient comparison on R¹lim is an isomorphism when F preserves
the top-cohomology product. -/
def topCoefficientIso : F.obj (topObstruction K a) ≅
    topObstruction (SequentialHolimMilnorCoefficients.mapped F K) a :=
  asIso (SequentialHolimMilnorCoefficients.left F K a)

theorem mapped_top_isZero (hTop : IsZero (topObstruction K a)) :
    IsZero (topObstruction (SequentialHolimMilnorCoefficients.mapped F K) a) :=
  (Iso.isZero_iff (topCoefficientIso (F := F) (K := K) (a := a))).mp (F.map_isZero hTop)

theorem mapped_sharp (hK : StageLE K a) (hTop : IsZero (topObstruction K a)) :
    HolimLE (SequentialHolimMilnorCoefficients.mapped F K) a :=
  sharp (mapped_stage_bound F hK) (mapped_top_isZero F hTop)

end PreservedTopProduct

end CochainComplex.SequentialMilnorAmplitudeCoefficients
