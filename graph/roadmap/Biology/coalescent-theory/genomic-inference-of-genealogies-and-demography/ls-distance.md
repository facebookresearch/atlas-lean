# Ls Distance

The **position-specific distance** of Speidel et al. (Supplementary Note, equations (16) and
(21)) from the target haplotype `x` to the haplotype `k` of a panel `H` of `K` haplotypes at the
site `ℓ`, the haplotypes being read at the sites `0, …, T`, in the model `derivedHmm K ρ p`:
`(log (K * W) - (T + 1) * log (1 - p)) / log (p / (1 - p))`, where `W` is the joint weight of `x`
and of copying `k` at `ℓ`: the sum of the joint weights of `x` and of the copying paths `z` with
`z ℓ = k`, the quantity `α_k(ℓ) β_k(ℓ)` of equation (19), which Speidel et al. compute by the
forward–backward algorithm. Speidel et al. take the prior probability of copying `k` at `ℓ` to be
`1 / K` (after equation (18)); with it, `K * W` is the likelihood of `x` given that `k` is copied
at `ℓ` (equation (20)), and `log (K * W)` is the logarithm of the posterior probability of copying
`k` at `ℓ` plus a term that does not depend on `k`.
