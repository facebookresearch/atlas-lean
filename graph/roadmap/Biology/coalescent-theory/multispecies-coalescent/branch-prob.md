# Branch Prob

The factor `p_{uv}(λ_b)` of the branch `b`, for `u` lineages entering it and `v` leaving it:
`1` on the root branch, `1` when no lineage enters (`u = 0`), and Tavaré's closed form
`tavareProb u v λ_b` otherwise. On the counts of a coalescent history these are probabilities:
the root branch has infinite length and its lineages coalesce to one (`p_{u1}(∞) = 1` for
`u ≥ 1`), an empty branch stays empty (`p_{00} = 1`), and Tavaré's closed form is the probability
that `u` lineages have `v` ancestors after time `λ_b` for `1 ≤ v ≤ u` and `λ_b ≥ 0`. Its other
values are conventions, not probabilities in general: `1` on the root branch for `v ≠ 1`, `1`
for `u = 0 < v`, and Tavaré's closed form outside `1 ≤ v ≤ u` or for `λ_b < 0`; such counts do
not occur on the branches of a coalescent history.
