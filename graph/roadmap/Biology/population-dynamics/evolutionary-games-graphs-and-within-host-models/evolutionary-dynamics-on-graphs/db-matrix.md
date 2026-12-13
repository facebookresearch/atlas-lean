# Transition matrix of the Moran process with Db updating on a weighted graph

**Transition matrix of the Moran process with Db updating on a weighted graph** (Yagoobi,
Sharma and Traulsen 2023, Appendix A.2). The finite vertex set `V` carries the weight matrix `W`,
with `w_vu = W v u` the weight of the link from `v` to `u`. A state is the set `S` of the vertices
occupied by mutants, of death parameter `t`; the other vertices hold wild types, of death parameter
`1`. In one step a vertex `v` is chosen to die with weight `d_S(v) / ∑_w d_S(w)`, where
`d_S(v) = t` for `v ∈ S` and `d_S(v) = 1` otherwise, and a vertex `u` with weight
`w_vu / ∑_l w_vl`; the offspring of `u` replaces the individual at `v`, so the next state is
`S ∪ {v}` if `u ∈ S` and `S \ {v}` otherwise. The entry at `(S, T)` is the sum of
`d_S(v) / ∑_w d_S(w) * (w_vu / ∑_l w_vl)` over the pairs `(u, v)` whose next state is `T`. The
formula is defined for every real matrix and every `t`, with Lean's convention `x / 0 = 0`; for
nonnegative weights with positive row sums, `t > 0` and a nonempty `V` the weights are the
probabilities of the source's process.

## Sources

- S. Yagoobi, N. Sharma and A. Traulsen, "Categorizing update mechanisms for graph-structured metapopulations", J. R. Soc. Interface 20 (2023) 20220769, Appendix A.1 and Appendix A.2, Eqs. (A.7)–(A.8) (the transition probabilities of the mutant count).
