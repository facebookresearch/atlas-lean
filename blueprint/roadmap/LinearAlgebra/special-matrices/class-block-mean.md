# Class block mean

For a real matrix `A` indexed by `ι`, a finite set `V` of indices, a
class map `c : ι → κ` and classes `p, q`, `classBlockMean A V c p q = S / N`, where
`S = ∑ (i, j) ∈ classBlockPairs V c p q, A i j` and `N = #(classBlockPairs V c p q)`:
the mean of `A i j` over `i, j ∈ V` with `c i = p` and `c j = q`. Lean convention: it is `0`
when no such pair exists.

## Sources

- Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results, "Pairwise class-averaging & saddles", paragraph 2 (averaging `{A_ij | i in p, j in q}`).
