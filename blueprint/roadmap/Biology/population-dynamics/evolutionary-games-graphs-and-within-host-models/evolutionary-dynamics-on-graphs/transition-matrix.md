# Transition matrix of the death-Birth Moran process

**Transition matrix of the death-Birth Moran process** on a weighted graph (Tkadlec,
Pavlogiannis, Chatterjee and Nowak 2020, Model section). The population structure on the finite
vertex set `V`, of size `N`, is the weight matrix `W`, with `w_uv = W u v` the weight of the edge
from `u` to `v`. A state is the set `S` of the vertices occupied by mutants, of fitness `r`; the
other vertices are occupied by residents, of fitness `1`. In one step a vertex `v` is chosen
uniformly at random to die, and a vertex `u` is chosen to place a copy of itself on `v` with
probability `w_uv f_S(u) / ∑_u' w_u'v f_S(u')`, where `f_S(u)` is `r` for `u ∈ S` and `1`
otherwise. The next state is `S ∪ {v}` if `u ∈ S`, and `S \ {v}` otherwise. The entry at `(S, T)`
is the probability of moving from `S` to `T` in one step: `1/N` times the sum, over the pairs
`(v, u)` whose next state is `T`, of `w_uv f_S(u) / ∑_u' w_u'v f_S(u')`.

For nonnegative weights, `r > 0`, a nonempty vertex set and an in-neighbour of positive weight at
every vertex, this is a stochastic matrix (`transitionMatrix_mem_rowStochastic`). The formula is
defined for every real matrix and every `r`, with Lean's convention `x / 0 = 0`.

## Sources

- J. Tkadlec, A. Pavlogiannis, K. Chatterjee and M. A. Nowak, "Limits on amplifiers of natural selection under death-Birth updating", PLoS Comput. Biol. 16 (2020) e1007494, Model section.
