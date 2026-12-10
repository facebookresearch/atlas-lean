# Gillespie–Wright–Fisher limit of the two-type logistic branching process

**Gillespie–Wright–Fisher limit of the two-type logistic branching process** (Dai Pra and Kern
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
since `μ {0} ≤ ∑ᵢ (i - 1)² μ {i}` and `μ {i ≥ 1} ≤ ∑ᵢ i ^ (2 + η) μ {i}`.
