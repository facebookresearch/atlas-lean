/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Process.Filtration
public import MathlibExt.Probability.Statistics.Survival.LeftTruncation

/-! # Landmark conditional survival and dynamic prediction -/

@[expose] public section

namespace WantedExt.Probability.Statistics.LandmarkConditionalSurvivalWanted

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory ENNReal

noncomputable def conditionalTail {p : ℕ} (κ : Kernel (Fin p → ℝ) ℝ)
    (s t : ℝ) (z : Fin p → ℝ) : ℝ :=
  (κ z (Set.Ioi t)).toReal / (κ z (Set.Ioi s)).toReal

private theorem conditionalTail_eq_zero {p : ℕ} (κ : Kernel (Fin p → ℝ) ℝ)
    (s t : ℝ) (z : Fin p → ℝ) (hz : (κ z (Set.Ioi s)).toReal = 0) :
    conditionalTail κ s t z = 0 := by
  simp only [conditionalTail, hz, div_zero]

private theorem horizon_mem (s w : ℝ) (hw : 0 < w) : s + w ∈ Set.Icc s (s + w) :=
  ⟨le_add_of_nonneg_right hw.le, le_rfl⟩

structure LandmarkPrediction (Ω : Type*) (p : ℕ) (s w : ℝ) where
  survival : Set.Icc s (s + w) → (Fin p → ℝ) → ℝ
  riskSet : Set Ω
  hazard : Set.Ioc s (s + w) → (Fin p → ℝ) → ℝ
  workingModel : Prop
  gridData : {k n : ℕ} →
    MathlibExt.Probability.Statistics.LeftTruncation.DelayedEntryData k n →
    (Fin n → Ω) → Prop

/-- **Landmark conditional survival and its working model.** Let `T > 0` be a measurable
event time on a filtered probability space, `s ≥ 0`, `P(T > s) > 0`, `w > 0`, and `Z` an
`F_s`-measurable history in `ℝᵖ`. The object has risk set `R = {ω | s < T ω}` and survival
`f(t,z) = (κ z (t,∞)).toReal / (κ z (s,∞)).toReal` for `t ∈ [s,s+w]`, where
`κ = condDistrib T Z P`. In particular its prediction is `f(s+w,z)`.

This quotient is conditional survival on histories with positive conditional survival to
`s`. Elsewhere it is the chosen zero extension by `x / 0 = 0`; such histories may have
positive mass under the unconditional law of `Z`. Its conditional-probability interpretation
is almost everywhere under `ν_s = (P.restrict R).map Z`, the unnormalized survivor history
distribution: there it agrees with the tail of `condDistrib T Z (P.restrict R)`.
Conditional distributions and this interpretation are only determined almost everywhere.

For an admissible landmark-specific baseline `base = λ₀(· | s)` (measurable, nonnegative
on `[s,s+w]`, and interval integrable) and coefficients `β = β(s)`, the candidate working
hazard is `λ(t,z) = base t * exp (β ⬝ᵥ z)` on `(s,s+w]`. The object's `workingModel`
predicate holds exactly when, for `ν_s`-almost every `z` and every `t ∈ [s,s+w]`,
`f(t,z) = exp (-exp (β ⬝ᵥ z) * ∫ u in s..t, base u)`. This specifies an absolutely
continuous working PH model for the same survivor conditional event-time law; it does
not assert that every event-time law satisfies that model.

For a finite sample `a : Fin n → Ω`, its `gridData D a` predicate holds exactly when
every `a i` lies in `R`, the prerequisite `DelayedEntryData` record has common entry index
`entryIndex D.time s`, exit time `min (T (a i)) (s+w)`, and event flag true exactly when
`T (a i) ≤ s+w`. Thus censoring is administrative at `s+w`; the prerequisite retains its
strict entry and increasing-grid conventions. Histories use only information available at
`s` through their `F_s`-measurability.

Sources: J. R. Anderson, K. C. Cain, and R. D. Gelber, "Analysis of survival by tumor
response", Journal of Clinical Oncology 1(11) (1983), 710–719,
https://doi.org/10.1200/JCO.1983.1.11.710; H. C. van Houwelingen, "Dynamic prediction by
landmarking in event history analysis", Scandinavian Journal of Statistics 34(1) (2007),
70–85, Sections 2–3, https://doi.org/10.1111/j.1467-9469.2006.00529.x; H. C. van Houwelingen
and H. Putter, Dynamic Prediction in Clinical Survival Analysis, Chapman & Hall/CRC (2012),
Chapter 7, https://doi.org/10.1201/b11311. -/
public def_wanted landmarkConditionalSurvival {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F_ : Filtration ℝ inferInstance)
    (T : Ω → ℝ) (hT : Measurable T) (hTpos : ∀ ω, 0 < T ω)
    (s w : ℝ) (hs : 0 ≤ s) (hSs : 0 < (P {ω | s < T ω}).toReal) (hw : 0 < w)
    (Z : Ω → Fin p → ℝ) (hZ : @Measurable Ω (Fin p → ℝ) (F_ s) inferInstance Z)
    (base : ℝ → ℝ) (hbase : Measurable base)
    (hbaseNonneg : ∀ t ∈ Set.Icc s (s + w), 0 ≤ base t)
    (hbaseInt : IntervalIntegrable base volume s (s + w)) (β : Fin p → ℝ) :
    let κ := condDistrib T Z P
    let ν := (P.restrict {ω | s < T ω}).map Z
    { L : LandmarkPrediction Ω p s w //
      L.riskSet = {ω | s < T ω} ∧
      (∀ (t : Set.Icc s (s + w)) z, L.survival t z = conditionalTail κ s t z) ∧
      (∀ (t : Set.Ioc s (s + w)) z, L.hazard t z = base t * Real.exp (β ⬝ᵥ z)) ∧
      (L.workingModel ↔ ∀ᵐ z ∂ν, ∀ t : Set.Icc s (s + w),
        L.survival t z =
          Real.exp (-Real.exp (β ⬝ᵥ z) * ∫ u in s..(t : ℝ), base u)) ∧
      (∀ {k n : ℕ}
        (D : MathlibExt.Probability.Statistics.LeftTruncation.DelayedEntryData k n)
        (a : Fin n → Ω), L.gridData D a ↔
          ∀ i, a i ∈ L.riskSet ∧
            D.entry i = MathlibExt.Probability.Statistics.LeftTruncation.entryIndex D.time s ∧
            D.time (D.exit i) = min (T (a i)) (s + w) ∧
            (D.event i = true ↔ T (a i) ≤ s + w)) }

end WantedExt.Probability.Statistics.LandmarkConditionalSurvivalWanted
