/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Mixed moment growth implies mixed sub-exponential tails

A tail bound from mixed linear and square-root growth of real moments.
-/

open MeasureTheory

namespace ProbabilityTheory

/-- **Mixed moment growth implies mixed sub-exponential tails.** If the $L^p$ norm of a real random
variable $Y$ is at most $a p + b \sqrt{p}$ for every real $p \ge p_0$, where $a, b \ge 0$ and
$p_0 \ge 1$, then for every $0 < \delta < 1$ the strict upper tail of the absolute value of $Y$ at
$e \, (a p_\delta + b \sqrt{p_\delta})$, with $p_\delta = \max(p_0, \log(e / \delta))$, has
probability at most $\delta$; the complementary event has probability at least $1 - \delta$.

The random variable is assumed almost everywhere strongly measurable.

Source: O. Bousquet, Y. Klochkov and N. Zhivotovskiy, *Sharper Bounds for Uniformly Stable
Algorithms*, COLT (2020), §2.2, Lemma 1 (moment-to-tail direction),
https://arxiv.org/abs/1910.07833. The lemma states the case $p_0 = 1$, where
$p_\delta = \log(e/\delta)$, with the constants $a$ and $b$ swapped: it writes the moment bound
$\sqrt{p}\,a + pb$. The arbitrary-cutoff form adapts the Markov argument in Appendix A. -/
public theorem_wanted mixedMomentGrowth_tail_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ)
    (hY : AEStronglyMeasurable Y μ) (a b p₀ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp₀ : 1 ≤ p₀)
    (hmoment : ∀ p : ℝ, p₀ ≤ p →
      eLpNorm Y (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (a * p + b * Real.sqrt p))
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ_lt_one : δ < 1) :
    let pδ := max p₀ (Real.log (Real.exp 1 / δ))
    let t := Real.exp 1 * (a * pδ + b * Real.sqrt pδ)
    μ.real {ω | t < |Y ω|} ≤ δ ∧ 1 - δ ≤ μ.real {ω | |Y ω| ≤ t}

end ProbabilityTheory
