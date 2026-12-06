/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.CancerCellFraction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

namespace WantedExt.Biology.ClonalGrowthRateWanted

open MeasureTheory
open MathlibExt.Biology.CancerGenomics.CancerCellFraction (ccfMLE)
open scoped BigOperators

/-- Arithmetic mean of a finite series. -/
noncomputable def mean {m : ℕ} (x : Fin m → ℝ) : ℝ :=
  (∑ i, x i) / m

/-- Centered sum of products; `centeredProduct t t` is the time spread. -/
noncomputable def centeredProduct {m : ℕ} (x y : Fin m → ℝ) : ℝ :=
  ∑ i, (x i - mean x) * (y i - mean y)

/-- Residual sum of squares for a line with intercept `a` and slope `r`. -/
noncomputable def residualSum {m : ℕ} (t y : Fin m → ℝ) (a r : ℝ) : ℝ :=
  ∑ i, (y i - (a + r * t i)) ^ 2

/-- OLS slope of log size against time, for positive sizes at distinct times. -/
noncomputable def logRate {m : ℕ} (t n : Fin m → ℝ) : ℝ :=
  centeredProduct t (fun i => Real.log (n i)) / centeredProduct t t

/-- Residual slope standard error; two visits have no residual degrees of freedom. -/
noncomputable def rateStandardError (k : ℕ) (t n : Fin (k + 2) → ℝ) : Option ℝ :=
  if k = 0 then none else
    let y := fun i => Real.log (n i)
    let r := logRate t n
    some (Real.sqrt (residualSum t y (mean y - r * mean t) r /
      ((((k + 2 : ℕ) : ℝ) - 2) * centeredProduct t t)))

/-- Finite doubling or halving time, absent for a constant size. -/
noncomputable def factorTwoTime (r : ℝ) : Option ℝ := by
  classical
  exact if r = 0 then none else some (Real.log 2 / |r|)

/-- Apply the same rate and earliest-visit back-extrapolation to a fraction series. -/
noncomputable def fitPair (k : ℕ) (t A : Fin (k + 2) → ℝ) (V : ℝ)
    (c : Fin (k + 2) → ℝ) : ℝ × ℝ :=
  let n := fun i => c i * A i * V
  let r := logRate t n
  (r, n 0 * Real.exp (-(r * t 0)))

/-- Joint uncertainty law obtained by fitting each series drawn from a supplied CCF posterior. -/
noncomputable def posteriorEstimates (k : ℕ) (t A : Fin (k + 2) → ℝ) (V : ℝ)
    (posterior : Measure (Fin (k + 2) → ℝ)) : Measure (ℝ × ℝ) :=
  Measure.map (fitPair k t A V) posterior

/-- Serial clonal-growth estimation from purity- and copy-number-corrected CCFs.
For `m = k + 2` strictly increasing visits after treatment starts at time zero, use
`ccfMLE` for the point fractions and `Nᵢ = cᵢ * Aᵢ * V` for absolute sizes. Positive
fractions, counts and volume are required for log kinetics; zero fractions are excluded.
The log-size OLS slope agrees with the two-visit secant, minimizes squared residuals with
an intercept, and has residual standard error `sqrt (RSS / ((m - 2) * S_tt))` when `m > 2`.
This reports the usual residual estimate without asserting confidence-interval coverage.
Back-extrapolation uses the earliest observation, rather than the fitted OLS intercept.
A constant-rate exponential model has affine log size and is recovered exactly. Nonzero
fitted rates give time `log 2 / |r|` to double or halve the fitted trajectory; zero gives none.
Uncertainty is the pushforward of a supplied joint posterior on fraction series, supported
almost surely on positive fractions at most one. No independence across visits is assumed.

Source: J. A. Burger, D. A. Landau, A. Taylor-Weiner et al., "Clonal evolution in patients
with chronic lymphocytic leukaemia developing resistance to BTK inhibition", Nature
Communications 7, 11589 (2016), Methods "ABSOLUTE analysis and clonal evolution mapping"
and "Mathematical analysis of clonal kinetics", https://doi.org/10.1038/ncomms11589. -/
public theorem_wanted clonalGrowthFromSerialCCF (k : ℕ)
    (t α q A : Fin (k + 2) → ℝ) (depth alt : Fin (k + 2) → ℕ) (V : ℝ)
    (ht : StrictMono t) (ht₀ : 0 ≤ t 0)
    (hα : ∀ i, 0 < α i ∧ α i ≤ 1) (hq : ∀ i, 1 ≤ q i)
    (hdepth : ∀ i, 0 < depth i) (halt : ∀ i, alt i ≤ depth i)
    (hc : ∀ i, 0 < ccfMLE (α i) (q i) (depth i) (alt i))
    (hA : ∀ i, 0 < A i) (hV : 0 < V)
    (posterior : Measure (Fin (k + 2) → ℝ)) [IsProbabilityMeasure posterior]
    (hposterior : ∀ᵐ c ∂posterior, ∀ i, c i ∈ Set.Ioc (0 : ℝ) 1) :
    let c := fun i => ccfMLE (α i) (q i) (depth i) (alt i)
    let N := fun i => c i * A i * V
    let y := fun i => Real.log (N i)
    let r := logRate t N
    let a := mean y - r * mean t
    let B := N 0 * Real.exp (-(r * t 0))
    let trajectory := fun s => B * Real.exp (r * s)
    (∀ i, c i ∈ Set.Ioc (0 : ℝ) 1 ∧ 0 < N i) ∧
    0 < centeredProduct t t ∧
    (k = 0 → r = (Real.log (N 1) - Real.log (N 0)) / (t 1 - t 0)) ∧
    (∀ a' r' : ℝ, residualSum t y a r ≤ residualSum t y a' r') ∧
    (k = 0 → rateStandardError k t N = none) ∧
    (0 < k → rateStandardError k t N =
      some (Real.sqrt (residualSum t y a r /
        ((((k + 2 : ℕ) : ℝ) - 2) * centeredProduct t t)))) ∧
    fitPair k t A V c = (r, B) ∧
    trajectory (t 0) = N 0 ∧
    (∀ N₀ r₀ : ℝ, 0 < N₀ →
      (∀ i, N i = N₀ * Real.exp (r₀ * t i)) →
      (∀ s : ℝ, Real.log (N₀ * Real.exp (r₀ * s)) = Real.log N₀ + r₀ * s) ∧
      (∀ i, y i = Real.log N₀ + r₀ * t i) ∧ r = r₀ ∧ B = N₀) ∧
    (r = 0 → factorTwoTime r = none) ∧
    (r ≠ 0 → factorTwoTime r = some (Real.log 2 / |r|) ∧ 0 < Real.log 2 / |r|) ∧
    (0 < r → ∀ s : ℝ, trajectory (s + Real.log 2 / |r|) = 2 * trajectory s) ∧
    (r < 0 → ∀ s : ℝ, trajectory (s + Real.log 2 / |r|) = trajectory s / 2) ∧
    Measurable (fitPair k t A V) ∧
    IsProbabilityMeasure (posteriorEstimates k t A V posterior) ∧
    (∀ S : Set (ℝ × ℝ), MeasurableSet S →
      posteriorEstimates k t A V posterior S = posterior ((fitPair k t A V) ⁻¹' S)) ∧
    (∀ᵐ c' ∂posterior, ∀ i, 0 < c' i * A i * V)

end WantedExt.Biology.ClonalGrowthRateWanted
