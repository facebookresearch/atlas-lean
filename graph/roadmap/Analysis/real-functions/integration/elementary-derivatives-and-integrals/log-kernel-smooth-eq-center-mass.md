# Log-space smoothing is a center of mass

`logKernelSmooth K T x y s` is Mathlib's
`Finset.centerMass` of the values `y i`, `i ∈ T`, with the weights `K (log s - log (x i))`.

## Sources

- Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results, "Contacts-vs-distance & expected", paragraph 2 (`P(s)` curves smoothed in log space).
