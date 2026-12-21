# Mass-action system of the competitive-inhibition mechanism

For any real rate constants `k₁, k₋₁, k₂, k₃, k₋₃` (no sign assumptions are needed for the polynomial rate identities), the mass-action vector field of the competitive-inhibition
network at each species is the rate of the displayed system: `s' = -k₁ e s + k₋₁ c`,
`i' = -k₃ e i + k₋₃ y`, `p' = k₂ c`, `c' = k₁ e s - (k₋₁ + k₂) c`, `y' = k₃ e i - k₋₃ y`,
`e' = -c' - y'`. Eilertsen, Schnell and Walcher write it with the conservation laws
`e = e₀ - c₁ - c₂` and `i = i₀ - c₂` substituted (`c₁ = c`, `c₂ = y`), as the three equations (75):
`s' = -k₁ (e₀ - c₁ - c₂) s + k₋₁ c₁`, `c₁' = k₁ (e₀ - c₁ - c₂) s - (k₋₁ + k₂) c₁`,
`c₂' = k₃ (e₀ - c₁ - c₂) (i₀ - c₂) - k₋₃ c₂`; the two forms agree on the states where those laws
hold.

## Sources

- J. Eilertsen, S. Schnell and S. Walcher, Bull. Math. Biol. 85 (2023), article 48, the network (74) and the system (75) of arXiv:2211.10836v2, Section 6.3.
