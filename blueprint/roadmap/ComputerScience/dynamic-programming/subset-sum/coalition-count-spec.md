# Coalition Count spec

Coalition counts by size and weight excluding one player. The players `Fin n`
represent the labels `1, …, n`, with natural-number weights, including zero.
The distinguished player `i : Fin n` supplies the nonempty player population.
Every coalition belongs to exactly its own weight-and-size bin; equal weights
preserve distinct players and hence singleton multiplicity. The `(0, 0)` bin contains just
the empty coalition and has count one, a bin has count zero if its size is at least `n` or its
weight exceeds the sum of the weights of the players other than `i`, the total count is
`2 ^ (n - 1)`, and a weight is attainable exactly when a bin at that weight is nonempty. The final
conjunct gives the complete tables for weights `(2, 1, 1)`: excluding the player of weight `2`, the
nonzero counts are `H(0, 0) = 1`, `H(1, 1) = 2` and `H(2, 2) = 1`; excluding either player of weight
`1`, they are `H(0, 0) = H(1, 1) = H(2, 1) = H(3, 2) = 1`.

## Sources

- Staudacher et al., *Computing power indices for weighted voting games via dynamic programming*, Operations Research and Decisions 31(2) (2021), §3, Theorem 2 (p. 129) and proof of Theorem 4 (p. 132), https://real.mtak.hu/138847/1/157620-20published.pdf; T. Matsui and Y. Matsui, *A survey of algorithms for calculating power indices of weighted majority games*, Journal of the Operations Research Society of Japan 43(1) (2000), §2 (p. 72) and §5.2 (pp. 78–79), https://orsj.org/wp-content/or-archives50/pdf/e_mag/Vol.43_01_071.pdf.
