/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.RamificationInertia.DifferentRamificationTower

/-!
# Tests for the different in a tower through the upper numbering
-/

open IsLocalRing MeasureTheory IsDiscreteValuationRing

variable {A C B : Type*} (K M L : Type*) [CommRing A] [CommRing C] [CommRing B] [Field K]
  [Field M] [Field L] [Algebra A K] [Algebra A C] [Algebra A B] [Algebra C B] [Algebra A M]
  [Algebra A L] [Algebra C M] [Algebra B L] [Algebra K M] [Algebra K L]
  [IsScalarTower A C B] [IsScalarTower A K M] [IsScalarTower A C M] [IsScalarTower A K L]
  [IsScalarTower A B L] [IsDomain A] [IsDiscreteValuationRing A] [IsFractionRing A K]
  [IsIntegrallyClosed A]
  [FiniteDimensional K M] [Algebra.IsSeparable K M] [IsIntegralClosure C A M]
  [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsIntegralClosure B A L]
  [IsDomain C] [IsDiscreteValuationRing C] [Module.IsTorsionFree A C]
  [IsLocalHom (algebraMap A C)] [Module.Finite A C] [Module.Flat A C]
  [Algebra.HasSeparableResidueFieldsAt A C (maximalIdeal A)]
  [IsDomain B] [IsDiscreteValuationRing B] [Module.IsTorsionFree A B]
  [IsLocalHom (algebraMap A B)] [Module.Finite A B] [Module.Flat A B]
  [Algebra.HasSeparableResidueFieldsAt A B (maximalIdeal A)]
  [Module.IsTorsionFree C B] [IsLocalHom (algebraMap C B)] [Module.Finite C B] [Module.Flat C B]
  (G Q : Type*) [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G A B]
  [Group Q] [Finite Q] [MulSemiringAction Q C] [IsGaloisGroup Q A C]

include K M L in
/-- (1.55), read as an equality of integrals: `v_K(𝔇_{L/M})` is the difference of the two
integrals of (1.54). -/
example :
    ((emultiplicity (maximalIdeal B) (differentIdeal C B)).toNat : ℝ) /
        (maximalIdeal B).ramificationIdx A =
      ∫ v in Set.Ioi (-1 : ℝ),
        ((Nat.card (Ideal.upperRamificationGroup Q (maximalIdeal C) v) : ℝ)⁻¹ -
          (Nat.card (Ideal.upperRamificationGroup G (maximalIdeal B) v) : ℝ)⁻¹) :=
  toNat_emultiplicity_differentIdeal_tower_div_eq_integral K M L G Q

include K M L in
/-- If the upper ramification groups of `Q` at `𝔪_C` and of `G` at `𝔪_B` have the same orders, the
different of `B` over `C` is trivial in the normalization of (1.55). -/
example (h : ∀ v : ℝ, Nat.card (Ideal.upperRamificationGroup Q (maximalIdeal C) v) =
      Nat.card (Ideal.upperRamificationGroup G (maximalIdeal B) v)) :
    ((emultiplicity (maximalIdeal B) (differentIdeal C B)).toNat : ℝ) /
        (maximalIdeal B).ramificationIdx A = 0 := by
  rw [toNat_emultiplicity_differentIdeal_tower_div_eq_integral K M L G Q]
  simp [h]
