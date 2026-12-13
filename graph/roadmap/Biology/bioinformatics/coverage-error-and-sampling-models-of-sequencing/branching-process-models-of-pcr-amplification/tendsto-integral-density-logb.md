# Observability of real-time PCR at cycle log base 1+v of K

Let `U` be an array of
independent variables uniform on `[0, 1]` under a probability measure `μ`, let `0 < v ≤ 1`,
and fix the initial count `z₀`. Along the Michaelis–Menten constants `K = (1 + v) ^ m`, for
which `log_{1+v} K = m` is an integer, the density after `m` cycles converges in distribution
to `limitFunction v (linearLimit v U z₀)` as `m → ∞`: for every bounded continuous
`g : ℝ → ℝ`, `∫ g (density v ((1 + v) ^ m) U z₀ m) dμ` converges to
`∫ g (limitFunction v (linearLimit v U z₀)) dμ`.

## Sources

- P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, Theorem 2, https://doi.org/10.1007/s00285-017-1154-1.
