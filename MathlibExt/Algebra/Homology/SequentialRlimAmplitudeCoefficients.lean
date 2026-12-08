/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialRlimAmplitude
public import MathlibExt.Algebra.Homology.SequentialMilnorAmplitudeDetection

/-!
# Coefficient transport and detection of derived-limit bounds

An exact additive functor F preserves the uniform stage upper bound
for a complex of inverse systems and hence the upper bound a+1 for
its derived inverse limit.

If F preserves the top-cohomology product, it transports the top R¹lim
obstruction and the sharper upper bound a. If F is also faithful,
it reflects that sharp bound.
Using these derived-limit statements for RΓ requires a separate identification.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SequentialRlimAmplitudeCoefficients

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C]
  [HasDerivedCategory C] [HasDerivedCategory (ℕᵒᵖ ⥤ C)]
  {D : Type uD} [Category.{vD} D] [Abelian D] [EnoughInjectives D]
  [HasCountableProducts D] [CountableAB4Star D]
  [HasDerivedCategory D] [HasDerivedCategory (ℕᵒᵖ ⥤ D)]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits
local instance : HasLimitsOfShape ℕᵒᵖ D := AbelianCountable.hasSequentialLimits
local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := CategoryTheory.InverseTower.enoughInjectives_inverseTower
local instance : EnoughInjectives (ℕᵒᵖ ⥤ D) := CategoryTheory.InverseTower.enoughInjectives_inverseTower

open SequentialMilnorAmplitude

abbrev mapped (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) := (AbelianInverseSystemCoefficients.complexes F).obj I

theorem mapped_stage {I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ} {a : ℤ}
    (hI : StageLE (InverseSystemInjectiveModels.tower I) a) :
    StageLE (InverseSystemInjectiveModels.tower (mapped F I)) a := by
  simpa only [AbelianInverseSystemCoefficients.tower_complexes] using
    SequentialMilnorAmplitudeCoefficients.mapped_stage_bound F hI

theorem mapped_one_step {I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ} {a : ℤ}
    (hI : StageLE (InverseSystemInjectiveModels.tower I) a) :
    SequentialRlimAmplitude.LE (mapped F I) (a + 1) :=
  SequentialRlimAmplitude.one_step (mapped_stage F hI)

section TopProduct

variable {I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ} {a : ℤ}
  [PreservesLimit (Discrete.functor
    (fun n : ℕ => ((InverseSystemInjectiveModels.tower I).obj (op n)).homology a)) F]

theorem mapped_sharp (hI : StageLE (InverseSystemInjectiveModels.tower I) a)
    (hTop : IsZero (topObstruction (InverseSystemInjectiveModels.tower I) a)) :
    SequentialRlimAmplitude.LE (mapped F I) a := by
  have ht := SequentialMilnorAmplitudeCoefficients.mapped_top_isZero F hTop
  apply SequentialRlimAmplitude.sharp (mapped_stage F hI)
  simpa only [AbelianInverseSystemCoefficients.tower_complexes] using ht

/-- Exact faithful coefficients preserving the top-cohomology product
preserve and reflect the sharp derived-limit upper bound. -/
theorem sharp_detection [F.Faithful] (hI : StageLE (InverseSystemInjectiveModels.tower I) a) :
    SequentialRlimAmplitude.LE (mapped F I) a ↔ SequentialRlimAmplitude.LE I a := by
  rw [SequentialRlimAmplitude.sharp_iff_top_isZero (mapped_stage F hI),
    SequentialRlimAmplitude.sharp_iff_top_isZero hI]
  simpa only [AbelianInverseSystemCoefficients.tower_complexes] using
    SequentialMilnorAmplitudeDetection.top_obstruction_isZero_iff (F := F)
      (K := InverseSystemInjectiveModels.tower I) (a := a)

end TopProduct

end CochainComplex.SequentialRlimAmplitudeCoefficients
