# Sampling VOLE from uniform coins

For a finite commutative ring `R` and any length `n`,
`Correlation.sample R n` is the pushforward of the uniform law on two length-`n` vectors and one
scalar, in order `(u, v, Δ)`, under `Correlation.ofCoins`. When `n = 0` the two vector factors
are singletons.
