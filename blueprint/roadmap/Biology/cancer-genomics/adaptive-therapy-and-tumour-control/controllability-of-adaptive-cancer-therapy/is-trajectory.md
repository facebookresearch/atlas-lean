# Trajectory

`x` solves `ẋ = f(x) + u g(x)` on `[0, ∞)` in the Carathéodory sense: `x` is
continuous on `[0, ∞)` and, for every `t ≥ 0` and each component `i`,
`xᵢ(t) = xᵢ(0) + ∫₀ᵗ (fᵢ(x(s)) + u(s) gᵢ(x(s))) ds`.

## Sources

- J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501, <https://doi.org/10.3389/fbioe.2020.00501>, Section 2, system (1), and Section 3, Eq. (8).
