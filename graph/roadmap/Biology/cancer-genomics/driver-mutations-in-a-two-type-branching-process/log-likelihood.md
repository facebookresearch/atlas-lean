# Log-likelihood of a time-resolved mutation tree

`L(T | θ, t, H, σ) = ∑_i θ_i t_i + ∑_i ∑_{j=1}^{d_i} log Δ_{i,j} - (∑_i θ_i) H + ∑_i c_i log θ_i`
with `Δ_{i,j} = t_{σ_{i,j}} - t_{σ_{i,j-1}}`, `c_i = 2 d_i + 1`, `σ_{i,0} = i` and `d_i` the
length of `σ i`. It is `log p` when the rates and the gaps between consecutive births are
positive (`poisson_mutation_likelihood`); elsewhere `Real.log`
takes its junk values (`log 0 = 0`).

## Sources

- Tsyvina et al. (2020), PMC7728263, Section 2.1, Eq. 2.
