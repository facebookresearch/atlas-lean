# Acquisition probability `R(T)`

For per-birth resistance-mutation probability `μ`,
`acquisitionProb b d μ T N₀` is `R(T) = 1 - (1 - μ)^{B(T)}` with `B(T) = birthCount b d T N₀`:
treating the number of births as fixed at `B(T)`, with each birth's daughter mutating
independently with probability `μ`, this is the probability that at least one resistance
mutation has arisen by time `T`. Hata et al. write it `R`, "the fraction of PC9 drug tolerant
pools that acquire a T790M mutation as a function of time (`T`)". Meaningful for `0 ≤ μ ≤ 1`,
`0 ≤ d < b` and `0 ≤ T`.

## Sources

- A. N. Hata, M. J. Niederst, H. L. Archibald et al., Nat. Med. 22 (2016), 262–269, Online Methods ("Mathematical modeling of evolution of T790M from drug tolerant cells").
