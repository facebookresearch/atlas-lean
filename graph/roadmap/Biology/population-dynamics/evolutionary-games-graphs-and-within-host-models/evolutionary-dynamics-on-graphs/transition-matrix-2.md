# Transition matrix of the birth-death Moran process with node-dependent fitness

**Transition matrix of the birth-death Moran process with node-dependent fitness** (Kaveh,
McAvoy, Chatterjee and Nowak 2020). A state is the set `S` of the vertices of the finite simple
graph `G` occupied by mutants; the other vertices are occupied by residents. The individual at `u`
has fitness `f_S(u) = a u` if `u ∈ S` and `f_S(u) = b u` otherwise. A step picks a vertex `u`,
with weight `f_S(u) / ∑_w f_S(w)`, and a vertex `v`, with weight `q(u, v)`: `q(u, v) = 1 / deg u`
for each neighbour `v` of `u` and `0` for the other vertices, except that a vertex `u` with no
neighbour has `q(u, u) = 1`. The offspring of `u` replaces the individual at `v`, so the next state
is `S ∪ {v}` if `u ∈ S` and `S \ {v}` otherwise. The entry at `(S, T)` is the sum of
`f_S(u) / ∑_w f_S(w) * q(u, v)` over the pairs `(u, v)` whose next state is `T`, with Lean's
convention `x / 0 = 0`. For positive fitness values these are the weights of the source's process,
in which the individual at `u` is chosen to reproduce with probability proportional to its fitness
and its offspring replaces the individual at a uniformly random neighbour.

## Sources

- K. Kaveh, A. McAvoy, K. Chatterjee and M. A. Nowak, "The Moran process on 2-chromatic graphs", PLoS Comput. Biol. 16 (2020) e1008402, Results section and Appendix, Eq. (22); the convention for a vertex with no neighbour, where the source's dispersal probability is not defined, is added here.
