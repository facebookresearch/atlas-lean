# Intersecting a Bernoulli random subset with a fixed set

For sets `u` and `v` of any type
and `p ∈ [0, 1]`, if each point of `u` is kept independently with probability `p`, then the kept
points that lie in `v` form the random subset of `u ∩ v` that keeps each point independently with
probability `p`: the pushforward of `setBer(u, p)` by `T ↦ T ∩ v` is `setBer(u ∩ v, p)`.

## Sources

- D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.5 (Definition 4 and Algorithm 3, the restricted sample `S_i = G̃_i ∩ S`), https://doi.org/10.1093/bioinformatics/btae047.
