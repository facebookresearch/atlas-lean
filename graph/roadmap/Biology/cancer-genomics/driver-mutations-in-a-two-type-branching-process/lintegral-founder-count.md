# Expected number of founder mutations (Eq. (4))

Let `0 < α < 1`, `0 < C` and
`0 < f < 1`. Under `arrivalLaw`, the expected number of points `ξ_j = founderPoint C α e j` of
the Poisson process on `(0, ∞)` with `ρ̄(x, ∞) = C x^{-α}` that are at least `f` times their sum
(`founderCount C α f`) is `SFS_{1A}(f) = founderSFS α f = sin (π α) / (π α) · (1 / f - 1)^α`.
With `C = c_α V₀` these are the type-1 families of Theorem 1, each founded by one advantageous
(type 1A) mutation, and the count is the number of type 1A mutations with frequency at least `f`
in the type-1 population.

## Sources

- H.-R. Tung, R. Durrett, PLoS Comput. Biol. 17 (2021) e1008701, Site frequency spectrum, Eq. (4).
