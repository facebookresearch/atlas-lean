# Slack matrix

Over a field `K`, given a coefficient matrix `A` with `m` rows
in ambient dimension `d`, and `n` listed points `v j ∈ K^d`, the entry in row `i` and column `j`
is `b i - (A *ᵥ v j) i`. In particular, this gives the slack matrix of a polytope described both
by `A x ≤ b` and as the convex hull of the listed points. The formula is defined for arbitrary
points; nonnegativity requires feasibility, not that the points generate the entire polytope.

## Sources

- Fiorini, Massar, Pokutta, Tiwary, and de Wolf (2015), §3, opening definition.
