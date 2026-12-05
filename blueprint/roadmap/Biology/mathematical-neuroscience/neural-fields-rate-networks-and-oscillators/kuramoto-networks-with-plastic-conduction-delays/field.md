# Field

For finite directed binary coupling with common real natural frequency `ω₀`, positive gain
`g` and fixed nonnegative edge lags `τᵢⱼ`, the velocity at row `i` of a full real history `ψ`
is `ω₀ + (g/N) ∑_{j ∈ incoming i} sin(ψⱼ(−τᵢⱼ) − ψᵢ(0))`. Here `N` is the number of
oscillators, not the in-degree; the row can contain a self-edge.
