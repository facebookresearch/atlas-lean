# Pay-off fitnesses of the three-strategy Moran process

For a pay-off matrix `M` (`M k l`
is the reward of an individual of type `k` from an interaction with one of type `l`), a selection
intensity `w` and a population of `N` individuals, the fitness of type `k` at the counts `x` is
`1 - w + w ∑_l M k l (x l - δ_{kl}) / (N - 1)`, with `δ_{kl} = 1` if `l = k` and `0` otherwise:
for the types A, B and C (`k = 0, 1, 2`) at the state `(i, j)`, the fitnesses `f_{ij}`, `g_{ij}`
and `h_{ij}` of Ferreira and Neves's (16). Lean's division gives the value `1 - w` for `N = 1`.

## Sources

- E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552), (16).
