# Monte Carlo consistency of the simulated p-value

Let `X 0, X 1, …` be random count
vectors on a probability space `(Ω, μ)`, pairwise independent and each distributed as the joint
null law `nullLaw q m` (total from the regional law `q`, positions multinomial with
probabilities proportional to the mutabilities `λ`). Then for an observed count vector `v₀`,
almost surely the fraction of the first `k` scenarios that have at least `∑ᵢ v₀ᵢ` mutations and
a strictly smaller joint null probability than `v₀` (`scenarioFraction`) converges to the
nucleotide-context `p`-value `contextPValue q m v₀` as `k → ∞`.

## Sources

- F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Results, "A framework for identifying driver genes in cancer" (fraction of random scenarios), and Online Methods, "Statistical analyses to identify driver genes" (Monte Carlo simulations), https://doi.org/10.1038/s41588-019-0572-y (PMC7031046).
