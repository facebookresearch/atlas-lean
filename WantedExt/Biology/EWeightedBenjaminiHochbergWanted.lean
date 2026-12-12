/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.MultipleTesting.BenjaminiHochberg
public import WantedExt.Biology.QuotientCombinerWanted

@[expose] public section

namespace WantedExt.Biology.EWeightedBenjaminiHochbergWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.MultipleTesting
open WantedExt.Biology.QuotientCombinerWanted
open scoped ENNReal

/-- **FDR control for e-weighted Benjamini–Hochberg.** The procedure applies BH at level α to
the clipped quotients Q(Pₖ, Eₖ), without normalizing the e-values.
For a finite nonempty family of measurable p-values and extended nonnegative e-values,
with valid true-null p-values and true-null e-value expectations at most one, independence
of the entire p-value and e-value vectors and positive regression dependence of the p-values
on the true nulls imply an FDR bound of `α * H0.card / K = π₀ * α`, where `π₀ = H0.card / K`.
No dependence restriction is imposed among the e-values, and `α ∈ [0, 1]`.

The dependence hypothesis uses increasing measurable sets and conditioning on `P k ≤ x`.
Its cross-multiplied form imposes no condition when a conditioning event has probability zero.
For thresholds below one this is the weighted BH procedure with unnormalized weights; at
threshold one the clipping matters. Only the unconditional bound is stated: conditionally on
the e-values, `α * ∑ₖ∈H₀ Eₖ / K` is false at `α = 1` (one null with `P ≡ 1`, `E ≡ 1/2` gives
FDP `1` but conditional bound `1/2`). At `α = 1` BH rejects every hypothesis, so the
unconditional bound holds with equality.

Source: N. Ignatiadis, R. Wang and A. Ramdas, "E-values as unnormalized weights in multiple
testing", Biometrika (2023), DOI 10.1093/biomet/asad057, Definitions 2.2, 2.4, 2.9 and 4.2,
Assumption 4.6 and Theorem 4.7 (with Theorem 4.3). -/
public theorem_wanted integral_falseDiscoveryProportion_epBH_le
    (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : ℕ) (hK : 0 < K) (H0 : Finset (Fin K))
    (P : Fin K → Ω → unitInterval) (E : Fin K → Ω → ℝ≥0∞)
    (hPm : ∀ k, Measurable (P k)) (hEm : ∀ k, Measurable (E k))
    (hP : ∀ k ∈ H0, IsValidPValue μ (fun ω => (P k ω : ℝ)))
    (hE : ∀ k ∈ H0, (∫⁻ ω, E k ω ∂μ) ≤ 1)
    (hPE : IndepFun (fun ω k => P k ω) (fun ω k => E k ω) μ)
    (hprds : ∀ k ∈ H0, ∀ A : Set (Fin K → unitInterval),
      MeasurableSet A → IsUpperSet A → ∀ x y : ℝ, x ≤ y →
        μ ({ω | (fun j => P j ω) ∈ A} ∩ {ω | (P k ω : ℝ) ≤ x}) *
            μ {ω | (P k ω : ℝ) ≤ y} ≤
          μ ({ω | (fun j => P j ω) ∈ A} ∩ {ω | (P k ω : ℝ) ≤ y}) *
            μ {ω | (P k ω : ℝ) ≤ x})
    (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∫ ω, falseDiscoveryProportion H0
      (bhRejections α (fun k => (quotientCombiner (P k ω) (E k ω) : ℝ))) ∂μ ≤
        α * H0.card / K

end WantedExt.Biology.EWeightedBenjaminiHochbergWanted
