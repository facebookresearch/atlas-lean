# Almost-sure large-population limit of the immunotherapy model

Let `M` be the parameters
of the model on finite genotype, phenotype, T-cell and cytokine types and `Pr` a probability
measure. For every event `r` let `Y r` be a Poisson process of rate `1` under `Pr`, the same for
every scale `K`, and for every scale `K` let almost every sample path `X K ω` of the counts solve
the random time-change equations of the model at scale `K` driven by the paths of the `Y r`
(`StochasticCRNLLN.IsChainPath (M.chain K)`). Suppose that almost surely the rescaled initial
counts `X K ω 0 / K` converge to `v₀` as `K → ∞`, and let `x` be a solution of the system of
Proposition 1 (`Params.IsSolution`) with `x 0 = v₀`. Then for every `T > 0`, almost surely the
rescaled counts `X K ω t / K` converge to `x t` uniformly in `t ∈ [0, T]` as `K → ∞`.

## Sources

- M. Baar, L. Coquille, H. Mayer, M. Hölzel, M. Rogava, T. Tüting and A. Bovier, *A stochastic model for immunotherapy of cancer*, Scientific Reports 6 (2016), 24169, Section 2.3, Proposition 1 (numbering of the preprint arXiv:1505.00452v3); the source derives it from S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), ch. 11, Theorem 2.1.
