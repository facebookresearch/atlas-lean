# Maximum-likelihood mutation rates

For birth times `t` and sampling time `H`, the rates
`θ_i = (2 d_i + 1) / (H - t_i)`, `d_i` the length of `σ i`: the zero of
`∂L/∂θ_i = t_i - H + (2 d_i + 1) / θ_i`, and the unique maximizer of `L` over positive rates when
`t_i < H` for all `i` (`poisson_mutation_likelihood`).

## Sources

- Tsyvina et al. (2020), PMC7728263, Section 2.1, Eq. 2 (the maximizer is derived from it here).
