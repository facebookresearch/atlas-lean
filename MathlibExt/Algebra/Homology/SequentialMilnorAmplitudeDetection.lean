/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialMilnorAmplitudeCoefficients
public import MathlibExt.Algebra.Homology.SequentialMilnorAmplitudeBands

/-!
# Detecting homotopy-limit bounds with faithful coefficients

An exact faithful additive functor F preserves and reflects zero
cohomology objects, and hence uniform stage cohomological bounds.
If F preserves ∏_n H^a(K_n), it also preserves and reflects vanishing
of the top R¹lim obstruction and, under the stage bound, the sharp upper bound.

Preservation of the product of tower complexes after applying F
degreewise gives a homotopy-limit homology comparison isomorphism.
Faithfulness then detects all upper, lower, and interval bounds.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SequentialMilnorAmplitudeDetection

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [EnoughInjectives D]
  [HasCountableProducts D] [CountableAB4Star D]
  (F : C ⥤ D) [F.Additive] [F.Faithful] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits
local instance : HasLimitsOfShape ℕᵒᵖ D := AbelianCountable.hasSequentialLimits
local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := CategoryTheory.InverseTower.enoughInjectives_inverseTower
local instance : EnoughInjectives (ℕᵒᵖ ⥤ D) := CategoryTheory.InverseTower.enoughInjectives_inverseTower

open SequentialMilnorAmplitude SequentialMilnorAmplitudeBands

theorem reflects_isZero {X : C} (hX : IsZero (F.obj X)) : IsZero X := by
  rw [IsZero.iff_id_eq_zero]
  apply F.map_injective
  rw [F.map_id, F.map_zero]
  exact hX.eq_of_src _ _

theorem stage_bound_iff (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (a : ℤ) :
    StageLE (SequentialHolimMilnorCoefficients.mapped F K) a ↔ StageLE K a := by
  constructor
  · intro h n q hq
    exact reflects_isZero F ((Iso.isZero_iff (NativeCoefficientHomology.iso F (K.obj (op n)) q)).mpr
      (h n q hq))
  · exact SequentialMilnorAmplitudeCoefficients.mapped_stage_bound F

section TopProduct

variable {K : ℕᵒᵖ ⥤ CochainComplex C ℤ} {a : ℤ}
  [PreservesLimit (Discrete.functor (fun n : ℕ => (K.obj (op n)).homology a)) F]

theorem top_obstruction_isZero_iff :
    IsZero (topObstruction (SequentialHolimMilnorCoefficients.mapped F K) a) ↔
      IsZero (topObstruction K a) := by
  constructor
  · intro h
    exact reflects_isZero F ((Iso.isZero_iff
      (SequentialMilnorAmplitudeCoefficients.topCoefficientIso (F := F) (K := K) (a := a))).mpr h)
  · exact SequentialMilnorAmplitudeCoefficients.mapped_top_isZero F

/-- Under the stage upper bound, exact faithful coefficients preserving
the top-cohomology product preserve and reflect the sharp upper bound. -/
theorem sharp_bound_iff (hK : StageLE K a) :
    HolimLE (SequentialHolimMilnorCoefficients.mapped F K) a ↔ HolimLE K a := by
  rw [sharp_iff_top_isZero (SequentialMilnorAmplitudeCoefficients.mapped_stage_bound F hK),
    sharp_iff_top_isZero hK]
  exact top_obstruction_isZero_iff F

end TopProduct

section ComplexProduct

variable {K : ℕᵒᵖ ⥤ CochainComplex C ℤ}
  [PreservesLimit (Discrete.functor (fun n : ℕ => K.obj (op n)))
    (F.mapHomologicalComplex (ComplexShape.up ℤ))]

def homologyCoefficientIso (q : ℤ) :
    F.obj ((sequentialHomotopyLimit K).homology q) ≅
      (sequentialHomotopyLimit (SequentialHolimMilnorCoefficients.mapped F K)).homology q :=
  asIso (SequentialHolimMilnorCoefficients.middle F K q)

theorem holim_homology_isZero_iff (q : ℤ) :
    IsZero ((sequentialHomotopyLimit (SequentialHolimMilnorCoefficients.mapped F K)).homology q) ↔
      IsZero ((sequentialHomotopyLimit K).homology q) := by
  constructor
  · intro h
    exact reflects_isZero F ((Iso.isZero_iff (homologyCoefficientIso (F := F) (K := K) q)).mpr h)
  · intro h
    exact (Iso.isZero_iff (homologyCoefficientIso (F := F) (K := K) q)).mp (F.map_isZero h)

theorem holim_upper_iff (a : ℤ) :
    HolimLE (SequentialHolimMilnorCoefficients.mapped F K) a ↔ HolimLE K a :=
  ⟨fun h q hq => (holim_homology_isZero_iff (F := F) (K := K) q).mp (h q hq),
   fun h q hq => (holim_homology_isZero_iff (F := F) (K := K) q).mpr (h q hq)⟩

theorem holim_lower_iff (b : ℤ) :
    HolimGE (SequentialHolimMilnorCoefficients.mapped F K) b ↔ HolimGE K b :=
  ⟨fun h q hq => (holim_homology_isZero_iff (F := F) (K := K) q).mp (h q hq),
   fun h q hq => (holim_homology_isZero_iff (F := F) (K := K) q).mpr (h q hq)⟩

theorem holim_band_iff (b a : ℤ) :
    HolimBand (SequentialHolimMilnorCoefficients.mapped F K) b a ↔ HolimBand K b a := by
  exact and_congr (holim_lower_iff F b) (holim_upper_iff F a)

end ComplexProduct

end CochainComplex.SequentialMilnorAmplitudeDetection
