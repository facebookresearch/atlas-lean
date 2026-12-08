/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Order.Monotone.Basic

/-! # Laughlin histogram equalization for optimal noiseless neural coding -/

@[expose] public section

namespace WantedExt.Biology.LaughlinHistogramEqualizationWanted

open MeasureTheory

/-- The stimulus cumulative distribution function `F(s) = ∫_{(-∞, s] ∩ I} p(u) du`,
as the set integral of the density `p` over `Set.Iic s ∩ I`. This agrees with
`∫_{inf I}^s p` and works when `inf I = -∞`. -/
noncomputable def cdf (p : ℝ → ℝ) (I : Set ℝ) (s : ℝ) : ℝ :=
  ∫ u in Set.Iic s ∩ I, p u

/-- The change-of-variables response density `p_Y(y) = p(g⁻¹(y)) / g'(g⁻¹(y))`
of the transformed response `Y = g(S)` on `(0, Rmax)`. -/
noncomputable def pushDensity (p g ginv : ℝ → ℝ) (y : ℝ) : ℝ :=
  p (ginv y) / deriv g (ginv y)

/-- The extended differential entropy of a response density `q` on `(0, Rmax)`,
`(∫⁻ (-(q log q))₊) - (∫⁻ (q log q)₊)` in `EReal`. This equals `-∫ q log q` when
integrable and is `⊥` (`-∞`) when the positive part is not integrable, so no
finite-entropy hypothesis is needed. -/
noncomputable def diffEntropyExt (q : ℝ → ℝ) (Rmax : ℝ) : EReal :=
  (∫⁻ y in Set.Ioo 0 Rmax, ENNReal.ofReal (-(q y * Real.log (q y)))).toEReal -
  (∫⁻ y in Set.Ioo 0 Rmax, ENNReal.ofReal (q y * Real.log (q y))).toEReal

/-- The stimulus law: Lebesgue measure restricted to `I` with density `p`. -/
noncomputable def stimulusMeasure (p : ℝ → ℝ) (I : Set ℝ) : Measure ℝ :=
  (volume.restrict I).withDensity (fun s => ENNReal.ofReal (p s))

/-- The response law candidate: Lebesgue measure on `(0, Rmax)` with density
`pushDensity p g ginv`. -/
noncomputable def responseMeasure (p g ginv : ℝ → ℝ) (Rmax : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioo 0 Rmax)).withDensity
    (fun y => ENNReal.ofReal (pushDensity p g ginv y))

/-- The uniform law on `(0, Rmax)` with constant density `1 / Rmax`. -/
noncomputable def uniformMeasure (Rmax : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioo 0 Rmax)).withDensity
    (fun _ => ENNReal.ofReal (1 / Rmax))

/-- **Laughlin histogram-equalization theorem for optimal noiseless neural coding.**
For a continuous scalar stimulus on an open interval with continuous strictly positive
density, mapped noiselessly through a `C¹` strictly increasing bijection onto a bounded
firing-rate range `(0, Rmax)`, the extended differential entropy of the output is uniquely
maximized by the scaled cumulative distribution function of the stimulus.

The stimulus interval is an arbitrary nonempty open interval `I` (possibly unbounded);
the integrability and probability-mass (`∫ p = 1`) hypotheses supply the finiteness,
measurability and normalization the terse page leaves implicit. The entropy is
extended-valued so the bound holds without a finite-entropy hypothesis, and the
pushforward equality identifies the Jacobian candidate as the law of `Y = g(S)`.

Sources: S. Laughlin, "A simple coding procedure enhances a neuron's information capacity,"
Zeitschrift für Naturforschung C 36(9–10) (1981), 910–912,
https://doi.org/10.1515/znc-1981-9-1040; P. Dayan and L. F. Abbott, Theoretical Neuroscience,
MIT Press, 2001, Ch. 4, §4.2, https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/. -/
public theorem_wanted laughlin_histogram_equalization
    (I : Set ℝ) (hI_open : IsOpen I) (hI_conn : I.OrdConnected)
    (hI_nonempty : I.Nonempty)
    (p : ℝ → ℝ)
    (hp_cont : ContinuousOn p I)
    (hp_pos : ∀ s ∈ I, 0 < p s)
    (hp_int : IntegrableOn p I)
    (hp_prob : ∫ s in I, p s = 1)
    (Rmax : ℝ) (hR : 0 < Rmax)
    (g ginv : ℝ → ℝ)
    (hg_diff : ContDiffOn ℝ 1 g I)
    (hg_mono : StrictMonoOn g I)
    (hg_maps : ∀ s ∈ I, g s ∈ Set.Ioo 0 Rmax)
    (hg_surj : ∀ y ∈ Set.Ioo 0 Rmax, ∃ s ∈ I, g s = y)
    (hg_deriv : ∀ s ∈ I, 0 < deriv g s)
    (hginv_maps : ∀ y ∈ Set.Ioo 0 Rmax, ginv y ∈ I)
    (hginv_left : ∀ s ∈ I, ginv (g s) = s)
    (hginv_right : ∀ y ∈ Set.Ioo 0 Rmax, g (ginv y) = y) :
    ContinuousOn (pushDensity p g ginv) (Set.Ioo 0 Rmax) ∧
    (∀ y ∈ Set.Ioo 0 Rmax, 0 < pushDensity p g ginv y) ∧
    (∀ s ∈ I, pushDensity p g ginv (g s) = p s / deriv g s) ∧
    IntegrableOn (pushDensity p g ginv) (Set.Ioo 0 Rmax) ∧
    (∫ y in Set.Ioo 0 Rmax, pushDensity p g ginv y = 1) ∧
    (Measure.map g (stimulusMeasure p I) =
      responseMeasure p g ginv Rmax) ∧
    diffEntropyExt (pushDensity p g ginv) Rmax ≤ (Real.log Rmax : EReal) ∧
    (diffEntropyExt (pushDensity p g ginv) Rmax = (Real.log Rmax : EReal) ↔
      ∀ s ∈ I, g s = Rmax * cdf p I s) ∧
    ((∀ s ∈ I, g s = Rmax * cdf p I s) →
      (∀ y ∈ Set.Ioo 0 Rmax, pushDensity p g ginv y = 1 / Rmax) ∧
      Measure.map g (stimulusMeasure p I) = uniformMeasure Rmax)

end WantedExt.Biology.LaughlinHistogramEqualizationWanted
