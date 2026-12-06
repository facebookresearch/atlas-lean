# PRF(UHF) composition, multi-query form

**PRF(UHF) composition, multi-query form** (Boneh and Shoup, Theorem 7.7, inequality (7.20)).
Let `H : K_H → M → X` be a keyed hash function and `F : K_F → X → T` a keyed function, on finite
types with `K_H`, `K_F` and `T` nonempty, and let `D` be a distinguisher with finite nonempty coins
that makes at most `Q` queries along every path. Then the PRF advantage of `D` against the
composition `prfUhf H F` is at most the PRF advantage of `prfReduction H D` against `F` plus the
probability that `collisionFinder Q D` wins the batch collision experiment for `H`.
