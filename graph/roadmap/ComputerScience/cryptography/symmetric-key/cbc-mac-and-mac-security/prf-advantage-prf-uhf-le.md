# PRF(UHF) composition

**PRF(UHF) composition** (Boneh and Shoup, Theorem 7.7, inequality (7.19)). Under the
hypotheses of `prfAdvantage_prfUhf_le_batch`, with `Q ≥ 1` and a message `m₀`, the PRF advantage
of `D` against `prfUhf H F` is at most the PRF advantage of `prfReduction H D` against `F` plus
`Q² / 2` times the probability that the pair adversary
`pairOfBatch Q m₀ (collisionFinder Q D)` wins the pair collision experiment for `H`.
