# Log-space smoothing commutes with scaling

Multiplying every value by `c` multiplies the
smoothed value by `c` (Mathlib's `Finset.centerMass_smul`):
`logKernelSmooth K T x (fun i => c * y i) s = c * logKernelSmooth K T x y s`.

## Sources

- Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results, "Contacts-vs-distance & expected", paragraph 2 (`P(s)` curves smoothed in log space).
