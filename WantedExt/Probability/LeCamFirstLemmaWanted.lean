/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.Contiguity
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Prokhorov

set_option autoImplicit false

public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open MathlibExt.Probability.Statistics.Contiguity (IsContiguous)

namespace WantedExt.Probability.LeCamFirstLemmaWanted

/-- **Le Cam's first lemma, general contiguity characterization.** For probability measures
`P n` and `Q n` on possibly varying measurable spaces, contiguity of `Q` with respect to `P`
is equivalent to each of the following: every subsequential distributional limit of
`dP n / dQ n` under `Q n` is strictly positive almost surely; every subsequential
distributional limit of `dQ n / dP n` under `P n` has expectation one; and every measurable
real statistic converging to zero in `P n`-probability converges to zero in `Q n`-probability.
If the forward likelihood ratios converge in distribution along the full sequence,
contiguity is equivalent to their limit having expectation one.

The existing `IsContiguous` is applied to the measures transported by `Sigma.mk n` to the
measurable disjoint union `Sigma Ω`; the first equivalence identifies this with the original
measurable-event condition. Limits are represented by their probability laws on `ℝ≥0`, with
`id` as the limiting random variable. Expectation is the nonnegative Lebesgue integral, so
expectation one includes finiteness. `rnDeriv` is the density of the absolutely continuous
part of the Lebesgue decomposition: no absolute-continuity assumption is imposed.
`toNNReal` replaces infinity by zero only on a null set, by `Measure.rnDeriv_lt_top`.

Sources: A. W. van der Vaart, *Asymptotic Statistics* (1998), Lemma 6.4,
https://doi.org/10.1017/CBO9780511802256; E. L. Lehmann and J. P. Romano,
*Testing Statistical Hypotheses*, 3rd ed. (2005), Theorem 12.3.1,
https://doi.org/10.1007/0-387-27605-X; L. Le Cam, "Locally asymptotically normal families of
distributions", *University of California Publications in Statistics* 3 (1960), 37–98. -/
theorem_wanted leCam_first_lemma
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P Q : (n : ℕ) → Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)] :
    let forward : (n : ℕ) → Ω n → ℝ≥0 :=
      fun n ω => ((Q n).rnDeriv (P n) ω).toNNReal
    let reverse : (n : ℕ) → Ω n → ℝ≥0 :=
      fun n ω => ((P n).rnDeriv (Q n) ω).toNNReal
    let contiguous : Prop :=
      IsContiguous (fun n => (Q n).map (Sigma.mk n))
        (fun n => (P n).map (Sigma.mk n))
    let events : Prop :=
      ∀ A : (n : ℕ) → Set (Ω n), (∀ n, MeasurableSet (A n)) →
        Tendsto (fun n => P n (A n)) atTop (𝓝 0) →
        Tendsto (fun n => Q n (A n)) atTop (𝓝 0)
    let positiveLimits : Prop :=
      ∀ (s : ℕ → ℕ), StrictMono s → ∀ ν : ProbabilityMeasure ℝ≥0,
        TendstoInDistribution (fun k => reverse (s k)) atTop id
          (fun k => Q (s k)) (ν : Measure ℝ≥0) →
        (ν : Measure ℝ≥0) {u | 0 < u} = 1
    let unitMeanLimits : Prop :=
      ∀ (s : ℕ → ℕ), StrictMono s → ∀ ν : ProbabilityMeasure ℝ≥0,
        TendstoInDistribution (fun k => forward (s k)) atTop id
          (fun k => P (s k)) (ν : Measure ℝ≥0) →
        ∫⁻ v, (v : ℝ≥0∞) ∂(ν : Measure ℝ≥0) = 1
    let transfersZero : Prop :=
      ∀ T : (n : ℕ) → Ω n → ℝ, (∀ n, Measurable (T n)) →
        (∀ ε : ℝ, 0 < ε →
          Tendsto (fun n => P n {ω | ε ≤ |T n ω|}) atTop (𝓝 0)) →
        ∀ ε : ℝ, 0 < ε →
          Tendsto (fun n => Q n {ω | ε ≤ |T n ω|}) atTop (𝓝 0)
    (contiguous ↔ events) ∧
      (contiguous ↔ positiveLimits) ∧
      (contiguous ↔ unitMeanLimits) ∧
      (contiguous ↔ transfersZero) ∧
      (∀ ν : ProbabilityMeasure ℝ≥0,
        TendstoInDistribution forward atTop id P (ν : Measure ℝ≥0) →
          (contiguous ↔ ∫⁻ v, (v : ℝ≥0∞) ∂(ν : Measure ℝ≥0) = 1))

end WantedExt.Probability.LeCamFirstLemmaWanted
