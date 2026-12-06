/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.Survival.CountingProcess
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! # Inverse instantaneous coalescence rate of a pairwise coalescence time -/

@[expose] public section

namespace WantedExt.Biology.InverseInstantaneousCoalescenceRateWanted

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.Probability.Statistics.CountingProcess.ContinuousTime

/-- Strict survival probability `Pr(T₂ > t)` for the coalescence-time law `F`. -/
noncomputable def survival (F : Measure ℝ) (t : ℝ) : ℝ≥0∞ :=
  F (Ioi t)

/-- The supremum of nonnegative times with positive survival, allowing infinite support. -/
noncomputable def survivalEndpoint (F : Measure ℝ) : ℝ≥0∞ :=
  ⨆ t : {t : ℝ // 0 ≤ t ∧ 0 < survival F t}, ENNReal.ofReal t.val

/-- IICR is the extended quotient on nonnegative times with positive survival;
`none` denotes an undefined value. -/
noncomputable def iicr (F : Measure ℝ) (f : ℝ → ℝ≥0∞) (t : ℝ) : Option ℝ≥0∞ :=
  if 0 ≤ t ∧ 0 < survival F t then some (survival F t / f t) else none

/-- The existing hazard-measure density for a specified density of `F`. -/
theorem hazardMeasure_eq_of_density (F : Measure ℝ) (f : ℝ → ℝ≥0∞)
    (hf : Measurable f) (hdensity : volume.withDensity f = F) :
    hazardMeasure F = volume.withDensity (fun t => f t * (F (Ici t))⁻¹) := by
  subst F
  exact hazardMeasure_withDensity hf

/-- The inverse instantaneous coalescence rate (IICR) of the law `F` of an almost surely
finite, nonnegative pairwise coalescence time is `R(t) / f(t)`, the reciprocal of the
hazard rate `f(t) / R(t)`, on `0 ≤ t < t_*`. Here `R(t) = Pr(T₂ > t)` and `t_*` is the
possibly infinite supremum of nonnegative times with positive survival. Absolute continuity
identifies strict survival with the closed tail used by `hazardMeasure_withDensity`.

A probability law on `ℝ` encodes almost sure finiteness, and `F (Iio 0) = 0` encodes
nonnegativity. The measurable density takes values in `[0, ∞]`; probability normalization
makes it finite almost everywhere. IICR is infinite when the density vanishes and survival
is positive, and is undefined when survival vanishes. Two measurable density representatives
of the same law give IICRs equal Lebesgue almost everywhere.

Sources: S. Boitard, A. Arredondo, L. Chikhi and O. Mazet, "Heterogeneity in effective size
across the genome: effects on the inverse instantaneous coalescence rate (IICR) and
implications for demographic inference under linked selection", Genetics (2022), definition
and Equation 2, https://doi.org/10.1093/genetics/iyac008; O. Mazet, W. Rodríguez, S. Grusea,
S. Boitard and L. Chikhi, "On the importance of being structured: instantaneous coalescence
rates and human evolution--lessons for ancestral population size inference?", Heredity 116
(2016), 362–371, Equations 5 and 9, https://doi.org/10.1038/hdy.2015.104. -/
public theorem_wanted iicr_eq_reciprocal_hazard (F : Measure ℝ) [IsProbabilityMeasure F]
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) (hnonneg : F (Iio 0) = 0)
    (hdensity : volume.withDensity f = F) :
    (∀ t : ℝ, F (Ici t) = survival F t) ∧
    (hazardMeasure F = volume.withDensity (fun t => f t / survival F t)) ∧
    (∀ t : ℝ, 0 ≤ t →
      (ENNReal.ofReal t < survivalEndpoint F ↔ 0 < survival F t)) ∧
    (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < survivalEndpoint F →
      iicr F f t = some (survival F t / f t) ∧
      iicr F f t = some ((f t / survival F t)⁻¹)) ∧
    (∀ t : ℝ, 0 ≤ t → 0 < survival F t → f t = 0 → iicr F f t = some ∞) ∧
    (∀ t : ℝ, 0 ≤ t → (iicr F f t = none ↔ survival F t = 0)) ∧
    (∀ g : ℝ → ℝ≥0∞, Measurable g → volume.withDensity g = F →
      iicr F f =ᵐ[volume] iicr F g)

end WantedExt.Biology.InverseInstantaneousCoalescenceRateWanted
