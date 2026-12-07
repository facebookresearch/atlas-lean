# Forward pass for the hitting weights of a profile HMM

Starting from
`m = A(B, M 1) = trans 0 M M` at node `1`, it lists for each node `i = 1, …, L` the triple
`(m, d, ι)` with `d = 1 - m` and `ι = m A(M i, I i) + d A(D i, I i)`, and passes
`m A(M i, M (i + 1)) + d A(D i, M (i + 1)) + ι A(I i, M (i + 1)) / (1 - A(I i, I i))` on to node
`i + 1`, where division follows the convention `x / 0 = 0`. It charges one unit of time for each
of the eleven arithmetic operations it makes at a node.

## Sources

- Schuster-Böckler, Schultz and Rahmann (2004), Proposition 1: the forward-type dynamic programming that computes the hitting probabilities. The cost model is not in the source.
