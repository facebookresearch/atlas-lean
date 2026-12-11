# Design matrix of sequence space

For a finite alphabet `A` and a length `ℓ`, the real matrix
with a row for each sequence `x : Fin ℓ → A` and a column for each subsequence feature $(S, s)$,
whose entry is $1$ if $x_i = s_i$ for every position $i \in S$ and $0$ otherwise.

## Sources

- introduced here, for the matrix `Φ` of S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning functions over biological sequence space: relating Gaussian process priors, regularization, and gauge fixing", J. Math. Biol. 92 (2026), article 78 (read at PubMed Central, PMC13128692), Sect. 2.1.
