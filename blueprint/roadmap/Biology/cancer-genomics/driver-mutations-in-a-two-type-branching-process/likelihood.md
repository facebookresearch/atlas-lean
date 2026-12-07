# Poisson mutation likelihood of a time-resolved mutation tree

For orderings `σ`, rates
`θ`, birth times `t` and sampling time `H`, the likelihood
`p(T | θ, t, H, σ) = ∏_{i=0}^{n} (∏_{j=1}^{d_i} θ_i² Δ_{i,j} e^{-θ_i Δ_{i,j}}) θ_i e^{-θ_i E_i}`
with `Δ_{i,j} = t_{σ_{i,j}} - t_{σ_{i,j-1}}` and `E_i = H - t_{σ_{i,d_i}}`: the product of the
factors `cloneFactor (θ i) t H i (σ i)`, with `σ_{i,0} = i` and `d_i` the length of `σ i`.

## Sources

- Tsyvina et al. (2020), PMC7728263, Section 2.1, Eq. 1.
