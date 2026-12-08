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
# Actual coefficient naturality of the native holim amplitude obstruction

Exact additive coefficients retain the uniform stage cohomology bound
through the original native homology coefficient isomorphisms. The
existing coefficient Milnor row identifies the top obstruction map with
the actual coefficient holim cohomology map under the earned top isomorphisms.

Preservation of the actual top homology product transports top R1lim
vanishing and therefore the sharp bound. This is a particular original
product condition, not an assumed output comparison or blanket exactness
of inverse limit.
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

/-- The original coefficient Milnor injection square is precisely the
native top obstruction comparison, including its original coefficient value. -/
@[reassoc]
theorem topIso_coefficient {K : ℕᵒᵖ ⥤ CochainComplex C ℤ} {a : ℤ} (hK : StageLE K a) :
    SequentialHolimMilnorCoefficients.left F K a ≫
        (topIso (SequentialHolimMilnorCoefficients.mapped F K) a (mapped_stage_bound F hK)).hom =
      F.map (topIso K a hK).hom ≫ SequentialHolimMilnorCoefficients.middle F K (a + 1) :=
  SequentialHolimMilnorCoefficients.injection_naturality F K a (a + 1) (by omega)

section PreservedTopProduct

variable {K : ℕᵒᵖ ⥤ CochainComplex C ℤ} {a : ℤ}
  [PreservesLimit (Discrete.functor (fun n : ℕ => (K.obj (op n)).homology a)) F]

/-- Native preservation of the actual preceding homology product gives
the original first-derived coefficient comparison isomorphism. -/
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
