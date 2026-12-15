# Final susceptible fraction from a state

For a basic reproduction number `σ₀`, a
susceptible fraction `x` and an infected fraction `y`,
`x∞(x, y) = finalSusceptibleOfFirstIntegral σ₀ μ(x, y)` with `μ(x, y) = x e^{-σ₀ (x + y)}`
(`firstIntegral`): `x∞(x, y) = -(1/σ₀) W₀(-σ₀ μ(x, y))` when `σ₀ μ(x, y) < e^{-1}`, with `W₀`
the principal real branch of the Lambert W function, and the conventions of
`finalSusceptibleOfFirstIntegral` otherwise.

## Sources

- Ketcheson, J. Math. Biol. 83 (2021) 7, Section 2.1, Eq. (5).
