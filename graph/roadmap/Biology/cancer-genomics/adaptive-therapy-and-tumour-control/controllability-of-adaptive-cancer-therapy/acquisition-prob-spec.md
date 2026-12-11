# Probability of acquiring resistance in a growing drug-tolerant population

Let
`0 ≤ d < b` be the death and birth rates of the cells of a drug-tolerant population of `N₀` cells
at time `0`, let `0 < μ < 1` be the probability that the daughter of a birth acquires a given
resistance mutation, and let `T ≥ 0`. Write `B = B(T)` for the expected number of births on
`[0, T]` as `MathlibExt.Probability.LinearBirthDeath.expectedBirths b d T N₀` defines it, the
integral over `[0, T]` of `b` times the mean size of the linear birth–death population, and
`R = R(T) = 1 - (1 - μ)^B` (`acquisitionProb b d μ T N₀`). Then:

1. `B = ∫₀ᵀ b N₀ e^{(b-d)t} dt = b N₀ (e^{(b-d)T} - 1) / (b - d)`;
2. `B = (b N₀ e^{(b-d)T} / (b - d)) (1 - e^{-(b-d)T})`: `B` is its large-time form
   `b N₀ e^{(b-d)T} / (b - d)` less the fraction `e^{-(b-d)T}` of it;
3. `μ B / (1 + μ B) ≤ R ≤ μ B / (1 - μ)`;
4. if `B ≥ 1`, then `R ≤ μ B`;
5. let `P` be a probability measure on a measurable space `Ω`, let `K : Ω → ℕ` be measurable with
   finite mean `E[K] = B`, and let `ξ i : Ω → Bool`, for `i : ℕ`, be measurable, independent,
   each `true` with probability `μ`, and jointly independent of `K`. (In the model, `K` is the
   number of births on `[0, T]` of the linear birth–death population of rates `b` and `d` in
   which no mutant daughter is removed, which coincides with the drug-tolerant population up to
   the first mutation, and `ξ i` says that the daughter of its `i`-th birth carries the mutation.)
   Then some `i < K` has `ξ i = true` with probability `1 - G_K(1 - μ)`, where `G_K(s) = E[s^K]`
   is the probability generating function of `K` (`MathlibExt.Probability.pgf`), and every event
   contained in that one, such as the establishment of a resistant lineage founded by time `T`,
   has probability at most `R`.

## Sources

- A. N. Hata, M. J. Niederst, H. L. Archibald et al., Nat. Med. 22 (2016), 262–269, Online Methods: the model, the count `b N₀ e^{(b-d)T} / (b - d)` of births on `[0, T]`, and the approximation of `1 - (1 - μ)^{b N₀ e^{(b-d)T} / (b - d)}` by `μ b N₀ e^{(b-d)T} / (b - d)`.
