# Is Feller Process

`Z` is **Feller's branching diffusion** with growth rate `m` started at `x₀` on the probability
space `(Ω, P)`: a process with continuous nonnegative paths, `Z 0 = x₀` almost surely, such that
`f(Z_t) - ∫₀ᵗ (A f)(Z_s) ds` is a martingale for the natural filtration of `Z`, for every test
function `f`, with the generator `A f(x) = x f''(x) / 2 + m x f'(x)`: the diffusion
`dZ = m Z dt + √Z dW`, which models a lineage with growth rate `m` and variance `1` in the
diffusion approximation.

## Sources

- Osmond, Otto and Martin (2020), Mathematical Analysis, after Eq. 2 (the diffusion approximation of the demography, after Martin et al. 2013).
