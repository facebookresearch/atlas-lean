/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.BranchingProcess.LogisticTwoType

/-!
# Gillespie–Wright–Fisher limit of the two-type logistic branching process

For each carrying capacity `K`, individuals of types `+` and `-` are replaced by `i` children at
rates `μp K {i}` and `μm K {i}`, die from competition at rate `m / K` times the population size,
and change type at rates `θp / K` (from `+` to `-`) and `θm / K` (from `-` to `+`)
(`MathlibExt.Probability.LogisticBranching.rateMeasure`). Dai Pra and Kern (2026, Theorem 2) show
that, started at carrying capacity, the numbers `(n₊, n₋)` of individuals of the two types at time
`K t`, divided by `K`, converge in law to `(1 - W, W)`, where `W` solves the Gillespie–Wright–Fisher
equation. The statement below is for the fraction of type `-` in the Skorokhod space `D([0, T])`
for every `T > 0`, with the limit identified by its martingale problem
(`IsGillespieWrightFisherSolution`).

The squared noise coefficient of the limit is `(m + vp w + vm (1 - w)) w (1 - w)`, as in Kern
(2025, Eq. (7.7)) and in the generator computed at the end of the proof of Theorem 2 of Dai Pra
and Kern (2026); the statement of their Theorem 2 prints a minus sign before
`(vp - vm) w² (1 - w)` (see
`MathlibExt.Probability.LogisticBranching.slowGenerator_comp_frequency`).

## References

* M. Dai Pra and J. Kern, *Multi-type logistic branching processes with selection: frequency
  process and genealogy for large carrying capacities*, Electron. J. Probab. 31 (2026),
  doi:10.1214/26-EJP1592; theorems and equations numbered as in arXiv:2507.12601v1.
* J. Kern, *Scaling limits in interacting particle systems*, PhD thesis, Technische Universität
  Berlin (2025), doi:10.14279/depositonce-23341, Chapter 7.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace WantedExt.Probability.BranchingProcess.LogisticTwoTypeWanted

open MathlibExt.Probability.LogisticBranching

universe u

/-- **Gillespie–Wright–Fisher limit of the two-type logistic branching process** (Dai Pra and Kern
2026, Theorem 2; Kern 2025, Theorem 7.2). For each `K`, let `μp K` and `μm K` be finite measures on
`ℕ`, and run the two-type logistic branching process with mutation with offspring rate measures
`μp K`, `μm K`, competition parameter `m`, mutation parameters `θp`, `θm` and carrying capacity
`K` (`rateMeasure`) from an initial state `(n₊, n₋)` with law `ν K` (`law`). Assume that `m > 0`,
`vp > 0`, `vm > 0` and `η > 0`, that the mean net reproduction rates satisfy
`offspringMean (μp K) = m + sp / K + o(1 / K)` and `offspringMean (μm K) = m + sm / K + o(1 / K)`,
that `offspringSecondMoment (μp K) → vp` and `offspringSecondMoment (μm K) → vm`, that
`∑ᵢ i ^ (2 + η) μp K {i}` and `∑ᵢ i ^ (2 + η) μm K {i}` are bounded in `K`, and that the initial
state divided by `K` converges in law to `(1 - W₀, W₀)`, where `W₀` has law `ρ`.

Then the martingale problem for the Gillespie–Wright–Fisher generator with parameters
`m, sp, sm, vp, vm, θp, θm` (`IsGillespieWrightFisherSolution`) has a solution `W`, on some
probability space and for some filtration, whose initial value has law `ρ`. For every such
solution and every `T > 0`, the path on `[0, T]` of the fraction of type `-` at time `K t`
(`frequencyPath`) converges in law in the Skorokhod space `D([0, T])` to the path of `W` on
`[0, T]` (`restrictPath`). The squared noise coefficient of the limit is
`(m + vp w + vm (1 - w)) w (1 - w)`, as in Kern (2025, Eq. (7.7)) and in the proof of Dai Pra and
Kern (2026, Theorem 2), whose statement prints a minus sign before `(vp - vm) w² (1 - w)`. Dai Pra
and Kern state the convergence of `(n₊, n₋)(K t) / K` to `(1 - W, W)`, in `D([0, ∞), ℝ²)` (Kern
2025, Theorem 7.2). They also assume that `μp K` and `μm K` converge in total variation to limit
measures (Dai Pra and Kern 2026, Eq. (3); Kern 2025, (7.3)–(7.4)), which is not a hypothesis
here: Dai Pra and Kern use that assumption only in the proof of their Theorem 1, and Kern (2025,
Lemma 7.7) only to bound the total masses of `μp K` and `μm K`, which the hypotheses above bound,
since `μ {0} ≤ ∑ᵢ (i - 1)² μ {i}` and `μ {i ≥ 1} ≤ ∑ᵢ i ^ (2 + η) μ {i}`. -/
theorem_wanted tendstoInDistribution_frequencyPath
    (μp μm : ℕ → Measure ℕ) [∀ K, IsFiniteMeasure (μp K)] [∀ K, IsFiniteMeasure (μm K)]
    (m θp θm : ℝ≥0) (sp sm vp vm η : ℝ) (hm : 0 < m) (hvp : 0 < vp) (hvm : 0 < vm)
    (hη : 0 < η)
    (hmeanp : Tendsto (fun K : ℕ => (K : ℝ) * (offspringMean (μp K) - m)) atTop (𝓝 sp))
    (hmeanm : Tendsto (fun K : ℕ => (K : ℝ) * (offspringMean (μm K) - m)) atTop (𝓝 sm))
    (hvarp : Tendsto (fun K => offspringSecondMoment (μp K)) atTop (𝓝 vp))
    (hvarm : Tendsto (fun K => offspringSecondMoment (μm K)) atTop (𝓝 vm))
    (hmom : ∃ C : ℝ≥0, ∀ K, ∫⁻ i, (i : ℝ≥0∞) ^ (2 + η) ∂μp K ≤ C ∧
      ∫⁻ i, (i : ℝ≥0∞) ^ (2 + η) ∂μm K ≤ C)
    (ν : ℕ → Measure (ℕ × ℕ)) [∀ K, IsProbabilityMeasure (ν K)] (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ]
    (hinit : TendstoInDistribution (fun (K : ℕ) (x : ℕ × ℕ) => ((x.1 : ℝ) / K, (x.2 : ℝ) / K))
      atTop (fun w => (1 - w, w)) ν ρ) :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 ‹_›)
        (W : ℝ≥0 → Ω → ℝ), IsProbabilityMeasure P ∧
        IsGillespieWrightFisherSolution m sp sm vp vm θp θm ℱ P W ∧ P.map (W 0) = ρ) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ≥0 ‹_›) (W : ℝ≥0 → Ω → ℝ),
        IsGillespieWrightFisherSolution m sp sm vp vm θp θm ℱ P W → P.map (W 0) = ρ →
        ∀ T : ℝ, 0 < T →
          TendstoInDistribution
            (fun K => frequencyPath (rateMeasure (μp K) (μm K) m θp θm K) K T) atTop
            (fun ω => restrictPath T W ω) (fun K => law (rateMeasure (μp K) (μm K) m θp θm K) (ν K))
            P

end WantedExt.Probability.BranchingProcess.LogisticTwoTypeWanted
