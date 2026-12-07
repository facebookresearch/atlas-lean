/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.MeromorphicPeriodPositionsGenericPeriodMapBijective

namespace MathlibExtTest.AlgebraicGeometry.MeromorphicPeriodPositionsGenericPeriodMapBijective

open _root_.CategoryTheory
open MathlibExt.AlgebraicGeometry
open LocalWittCoefficientFields RelativeFarguesFontaineRings MarkedUntiltingPeriodModels
open LocalCoefficientScalarFrames AnalyticTateAdicModels AffinoidPeriodRings
open AnalyticGroupTorsorSites AnalyticBundleModifications AnalyticMeromorphicCoordinates
open MeromorphicHeckeModels MeromorphicPeriodPositionMaps
open WantedExt.AlgebraicGeometry.MeromorphicPeriodPositions (genericPeriodMap_bijective)

variable (p : ℕ) [Fact p.Prime] {E : MixedField p} (K : CoefficientData p E)
  (R : AffineRealization p) (I : IntegerPresentation p K)
  (A : RelativeFFCurveFamilies.Family p K I) {S : Base p K}
  (T : Untilting p K S) (D : UntiltingCartierModels.Divisor p K R I A T)
  (V : UntiltingCartierChartModels.PeriodChart p K R I A T D)
  {X Z : ESpace p E.field} (d : Z ⟶ X) (U : Puncture p E.field d)
  (Q : PoleChart p E.field d U)
  (B : PeriodBridge p K R I A T D V d U Q)

local notation "Formal" => FormalRing p E.field d U Q
local notation "Period" => DeRhamPlus p V.chart.refinement.untilt.affine.pair
local notation "t" => formalParameter p E.field d U Q
local notation "s" => V.parameter.value
local notation "t₂" =>
  (Subtype.mk (t ^ 2) (Iff.mpr (Submonoid.mem_powers_iff (t ^ 2) t) (Exists.intro 2 rfl)))
local notation "s₂" =>
  (Subtype.mk (s ^ 2) (Iff.mpr (Submonoid.mem_powers_iff (s ^ 2) s) (Exists.intro 2 rfl)))
local notation "e" => positivePeriod p K R I A T D V d U Q B.toCompletionDictionary
local notation "f" => genericPeriodMap p K R I A T D V d U Q B

-- On fractions with denominator t², equality of images implies equality of fractions.
-- Compare the numerators after clearing the denominator, allowing for localization torsion.
example (a b : Formal)
    (h : f (IsLocalization.mk' (Localization.Away t) a t₂) =
      f (IsLocalization.mk' (Localization.Away t) b t₂)) :
    IsLocalization.mk' (Localization.Away t) a t₂ =
      IsLocalization.mk' (Localization.Away t) b t₂ := by
  have hcoeff : algebraMap Period (Localization.Away s) (e a) =
      algebraMap Period (Localization.Away s) (e b) := by
    rw [← genericPeriodMap_coefficients p K R I A T D V d U Q B a,
      ← genericPeriodMap_coefficients p K R I A T D V d U Q B b,
      ← IsLocalization.mk'_spec (Localization.Away t) a t₂,
      ← IsLocalization.mk'_spec (Localization.Away t) b t₂, map_mul, map_mul, h]
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq s hcoeff
  have hkill : t ^ n * a = t ^ n * b := (e).injective <| by
    simp only [map_mul, map_pow, B.parameter, mul_pow, mul_assoc, hn]
  have heq := (IsLocalization.eq_iff_exists (Submonoid.powers t) (Localization.Away t)).2
    ⟨⟨t ^ n, n, rfl⟩, hkill⟩
  exact IsLocalization.mk'_eq_iff_eq_mul.mpr
    (heq.trans (IsLocalization.mk'_spec (Localization.Away t) b t₂).symm)

-- The preimage of a/s² has numerator e⁻¹(u² * a) and denominator t², where e(t) = u * s.
example (a : Period) :
    f (IsLocalization.mk' (Localization.Away t) ((e).symm (B.parameterUnit.val ^ 2 * a)) t₂) =
      IsLocalization.mk' (Localization.Away s) a s₂ := by
  let x := IsLocalization.mk' (Localization.Away t) ((e).symm (B.parameterUnit.val ^ 2 * a)) t₂
  have h := congrArg f (IsLocalization.mk'_spec (Localization.Away t)
    ((e).symm (B.parameterUnit.val ^ 2 * a)) t₂)
  change f (x * algebraMap Formal (Localization.Away t) (t ^ 2)) = _ at h
  rw [map_mul, genericPeriodMap_coefficients, genericPeriodMap_coefficients,
    RingEquiv.apply_symm_apply, map_pow e, B.parameter, mul_pow, map_mul, map_mul,
    mul_left_comm] at h
  have hu : IsUnit (algebraMap Period (Localization.Away s) (B.parameterUnit.val ^ 2)) :=
    (B.parameterUnit.isUnit.pow 2).map _
  exact IsLocalization.eq_mk'_iff_mul_eq.mpr (hu.mul_left_cancel h)

-- A client gets a unique preimage of 1/s² through the public bijectivity result.
example : ∃! x, f x = IsLocalization.mk' (Localization.Away s) 1 s₂ :=
  (genericPeriodMap_bijective p K R I A T D V d U Q B).existsUnique _

end MathlibExtTest.AlgebraicGeometry.MeromorphicPeriodPositionsGenericPeriodMapBijective
