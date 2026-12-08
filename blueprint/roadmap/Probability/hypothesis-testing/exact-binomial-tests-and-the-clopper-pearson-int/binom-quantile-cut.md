# Quantile cut of the one-sided binomial test

For `n` trials, success probability `p` and
level `α`, `binomQuantileCut n p α` is the largest `q ∈ {0, …, n}` with
`α ≤ binomTail n q p = ∑_{q ≤ j ≤ n} C(n, j) p ^ j (1 - p) ^ (n - j)` (`Nat.findGreatest`), and
`0` if no `q ≤ n` satisfies this inequality.

## Sources

- D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.3, Definition 3 (with `p = A ^ k`), https://doi.org/10.1093/bioinformatics/btae047.
