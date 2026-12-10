# First-price Bayes–Nash equilibrium with uniform values

Let `n ≥ 2` bidder values be
mutually independent and uniform on `[0, 1]`, and let every bidder `j ≠ i` bid
`β_FP(X j) = (n - 1) X j / n` in the first-price auction `firstPrice n`. For a value
`v ∈ [0, 1]`, no legal bid `z ≥ 0`, including bids above the equilibrium range
`[0, (n - 1) / n]`, gives bidder `i` a higher expected utility than `β_FP(v)`.

## Sources

- W. Vickrey (1961), p. 16, gives this bid for `N` bidders and states without proof that no deviation is profitable; Nisan et al. (2007), Lemma 9.45, prove the case of two bidders. The comparison with every bid `z ≥ 0` for `n ≥ 3`, with ties shown to have probability zero, is proved here.
