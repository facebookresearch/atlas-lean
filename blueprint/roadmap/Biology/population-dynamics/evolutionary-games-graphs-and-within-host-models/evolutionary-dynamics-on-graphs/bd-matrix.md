# Transition matrix of the Moran process with Bd updating on a weighted graph

**Transition matrix of the Moran process with Bd updating on a weighted graph** (Yagoobi,
Sharma and Traulsen 2023, Appendix A.2). The finite vertex set `V` carries the weight matrix `W`,
with `w_uv = W u v` the weight of the link from `u` to `v`. A state is the set `S` of the vertices
occupied by mutants, of birth parameter `r`; the other vertices hold wild types, of birth parameter
`1`. In one step a vertex `u` is chosen to reproduce with weight `f_S(u) / ∑_w f_S(w)`, where
`f_S(u) = r` for `u ∈ S` and `f_S(u) = 1` otherwise, and a vertex `v` with weight
`w_uv / ∑_l w_ul`; the offspring of `u` replaces the individual at `v`, so the next state is
`S ∪ {v}` if `u ∈ S` and `S \ {v}` otherwise. The entry at `(S, T)` is the sum of
`f_S(u) / ∑_w f_S(w) * (w_uv / ∑_l w_ul)` over the pairs `(u, v)` whose next state is `T`. The
formula is defined for every real matrix and every `r`, with Lean's convention `x / 0 = 0`; for
nonnegative weights with positive row sums, `r > 0` and a nonempty `V` the weights are the
probabilities of the source's process.

## Sources

- S. Yagoobi, N. Sharma and A. Traulsen, "Categorizing update mechanisms for graph-structured metapopulations", J. R. Soc. Interface 20 (2023) 20220769, Appendix A.1 and Appendix A.2, Eqs. (A.5)–(A.6) (the transition probabilities of the mutant count).
