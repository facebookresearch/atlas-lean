# Conditional mean of the next generation

Let `U` be an array of independent variables
uniform on `[0, 1]` under a probability measure `μ`, and let `p z ∈ [0, 1]` for every `z`. Then
for every cycle `n` and size `z`, on the event `{process p U z₀ n = z}` the next generation has
integral `z (1 + p z)` times the probability of the event:
`∫ ω in {process p U z₀ n = z}, process p U z₀ (n + 1) ω = z (1 + p z) μ.real {…}`.

## Sources

- P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, Eq. (2) and the display after it (`E(X_n | X_{n-1} = x) = f(x)`), https://doi.org/10.1007/s00285-017-1154-1.
