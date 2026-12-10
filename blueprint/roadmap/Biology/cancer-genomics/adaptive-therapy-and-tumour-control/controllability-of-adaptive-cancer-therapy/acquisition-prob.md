# Probability of acquiring resistance by time `T`

For a drug-tolerant population of `N₀`
cells at time `0`, whose cells divide at rate `b` and die at rate `d`, and in which the daughter of
each birth acquires a given resistance mutation with probability `μ`, `acquisitionProb b d μ T N₀`
is `R(T) = 1 - (1 - μ)^{B(T)}`, where `B(T)` is the expected number of births on `[0, T]` as
`MathlibExt.Probability.LinearBirthDeath.expectedBirths b d T N₀` defines it: the integral over
`[0, T]` of `b` times the mean size, which is `∫₀ᵀ b N₀ e^{(b-d)t} dt` for `0 ≤ b`, `0 ≤ d` and
`0 ≤ T` (`MathlibExt.Probability.LinearBirthDeath.expectedBirths_eq_integral`). Among `n` births
whose daughters mutate independently with probability `μ`, some daughter mutates with probability
`1 - (1 - μ)^n` (`MathlibExt.Probability.measureReal_exists_lt_eq_one_sub_pow`), and `R(T)` puts
`B(T)` in place of `n`. Meaningful for `0 ≤ μ ≤ 1`, `0 ≤ b`, `0 ≤ d` and `0 ≤ T`.

## Sources

- A. N. Hata, M. J. Niederst, H. L. Archibald et al., Nat. Med. 22 (2016), 262–269, Online Methods, where `b N₀ e^{(b-d)T} / (b - d)`, the large-time form of `B(T)`, takes the place of `n`.
