# Phase-estimation coefficient

For `N : ℕ` and a real offset `δ`,
`peAmp N δ = (1 / N) * ∑ y ∈ Finset.range N, exp (2 * π * i * δ * y)`. For `N = 2 ^ m` this is
the normalized geometric sum of Cleve et al., equation (5.3).
