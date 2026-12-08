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
# Faithful coefficient detection of native holim amplitude

A faithful additive coefficient functor reflects actual zero objects
through the original identity and zero maps. Exactness therefore detects
uniform stage cohomology amplitude by the native homology comparison.

Preservation of the actual top cohomology product detects the top R1lim
obstruction and sharp amplitude, even without an assumed holim comparison
isomorphism. Preservation of the actual complex product gives the native
holim coefficient isomorphism in every degree and detects full upper,
lower and interval amplitudes. All maps are the original coefficient and
Milnor maps; no output zero-object or amplitude result is supplied.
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

/-- The sharp bound is detected by faithful coefficients through the
actual top product only, using the original top-obstruction equivalence. -/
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
