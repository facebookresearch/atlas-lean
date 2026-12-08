# Law of large numbers in probability for the immunotherapy model

Let `Pr` be a
probability measure. For every scale `K` and event `r` let `Y K r` be a Poisson process of rate
`1` under `Pr`, and let almost every sample path `X K ω` of the counts solve the random
time-change equations of the model at scale `K` driven by the paths of the `Y K r`
(`StochasticCRNLLN.IsChainPath (chain M K)`). Let `x` be a solution of the large-population
system (`IsSolution`), and suppose that the `ℓ¹` distance between the rescaled initial counts
`X K ω 0 / K` and `x 0` tends to `0` in probability as `K → ∞`. Then for every `T` and every
`ε > 0` the (outer) probability that `‖X K ω t / K - x t‖₁ ≥ ε` at some time `t ∈ [0, T]` tends
to `0` as `K → ∞`.

## Sources

- Baar et al. (2016), Section 2.3, Proposition 1, which states the almost-sure form for a joint realization of the processes and derives it from S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), ch. 11, Theorem 2.1 (numbering of the preprint arXiv:1505.00452v3).
