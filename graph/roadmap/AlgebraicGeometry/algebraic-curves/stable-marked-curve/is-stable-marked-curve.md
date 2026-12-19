# Stable `n`-marked curves of genus `g`

Let `k` be an algebraically closed field, `C` a
`k`-scheme and `p₁, …, pₙ : Spec k ⟶ C` morphisms. Then `(C; p₁, …, pₙ)` is a stable `n`-marked
curve of genus `g` if it is a prestable `n`-marked curve of genus `g` (`IsPrestableMarkedCurve`)
and every irreducible component `Z` of `C` satisfies `2 g_Z - 2 + n_Z > 0`, where `g_Z` is the
genus of its normalization (`componentGenus`) and `n_Z` its number of special points
(`specialPointCount`).

## Sources

- Knudsen (1983), §1, Definition 1.1; Deligne and Mumford (1969), §1, Definition 1.1, for `n = 0`. Knudsen requires condition (iv), at least three special points, of the nonsingular rational components only, under the standing hypothesis `2g - 2 + n > 0`; the inequality for every component is the form of the planned page.
