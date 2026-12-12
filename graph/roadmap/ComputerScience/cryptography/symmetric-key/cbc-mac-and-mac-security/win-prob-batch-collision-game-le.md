# Single pairs bound multi-query collisions

**Single pairs bound multi-query collisions** (Boneh and Shoup, Lemma 7.1, inequality (7.2)).
Let `H` be a keyed hash function with a finite nonempty key type, `valid` a validity predicate on
messages, `Q ≥ 1` a natural number, `m₀` a message and `A` a list adversary with finite nonempty
coins whose lists have at most `Q` entries. Then the probability that `A` wins the batch collision
experiment for `H` is at most `Q² / 2` times the probability that the pair adversary
`pairOfBatch Q m₀ A` wins the pair collision experiment for `H`.
