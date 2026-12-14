# Generator of the interacting Wright–Fisher diffusions

For a drift field `m` and colony
weights `ρ`:
`(L f)(x) = ∑_i (m(x)_i ∂_i f(x) + x_i (1 - x_i) / (2 ρ_i) ∂_i ∂_i f(x))`, where `∂_i f` is
`MetaMathlibExt.partialDeriv f i`: drift field `m` and diffusion coefficient
`x_i (1 - x_i) / ρ_i` in colony `i`.

## Sources

- Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769, eqs. (2.1) and (2.5).
