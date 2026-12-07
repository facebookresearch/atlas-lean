# The count of mutations in a set is negative binomial

**The count of mutations in a set is negative binomial** (Sherman et al. 2022, Methods). Let
`p` be a probability distribution over the possible mutations `ι` of a region, so that a set `I`
of them has probability `∑_{i ∈ I} p i ∈ [0, 1]` (`sum_mem_unitInterval`), and let `C > 0`. Given
the regional rate `λ ~ rateLaw μ σsq`, `μ, σsq > 0`, the region carries `X ~ Po(C λ)` mutations, of
which `Bin(X, ∑_{i ∈ I} p i)` fall in `I`. The number of mutations in `I` then has the law
`NegativeBinomial(α, 1 / (1 + C θ ∑_{i ∈ I} p i))`, with shape `α = μ² / σsq` and scale
`θ = σsq / μ`.
