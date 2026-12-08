# Fixed-horizon law of large numbers for density-dependent splitting

Let `U` be an
array of independent variables uniform on `[0, 1]` under a probability measure `μ`, let
`g : ℝ → ℝ` be continuous on `[0, ∞)` with `g x ∈ [0, 1]` for `x ≥ 0`, and for `K > 0` let the
splitting probability at size `z` be `g (z / K)`. Let the initial numbers `z₀ K` satisfy
`z₀ K / K → x₀` as `K → ∞`. Then for every cycle `n` the density
`process (fun z ↦ g (z / K)) U (z₀ K) n / K` converges in probability, as `K → ∞`, to the
constant `F^[n] x₀`, where `F x = x (1 + g x)`.

## Sources

- P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, Theorem 1 (stated there for `g x = v / (1 + x)`, after Kurtz 1970 and Klebaner 1993), https://doi.org/10.1007/s00285-017-1154-1.
