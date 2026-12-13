# Compound Poisson law on `ℕ`

For a measure `η` on `ℕ` with total mass `m = η.real univ`,
`compoundPoissonLaw η = ∑_{n ≥ 0} (e^{-m} / n!) η^{*n}`
with the convolution powers `Measure.convPow`; an infinite `η` has `m = 0` by the convention of
`ENNReal.toReal`.

## Sources

- R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010); arXiv:1003.1927, Section 2 (`Z₁(t)` as the sum, over the points of a Poisson process, of independent clone sizes) and Section 1.1 (the Laplace transform of `Z₁(t)` after Theorem 2).
