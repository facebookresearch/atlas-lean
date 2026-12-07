# Threshold cycle for a general Michaelis–Menten constant

Let `U` be an array of
independent variables uniform on `[0, 1]` under a probability measure `μ`, let `0 < v ≤ 1`,
and fix the initial count `z₀`. Write `n K = ⌊log_{1+v} K⌋₊`. As `K → ∞`, the difference
`density v K U z₀ (n K) - limitFunction v (linearLimit v U z₀ (1 + v) ^ (n K - log_{1+v} K))`
converges to `0` in probability, the real power being `Real.rpow`.

## Sources

- P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, Remark 2 (the rounding correction, stated there as convergence in distribution to `0`), https://doi.org/10.1007/s00285-017-1154-1.
