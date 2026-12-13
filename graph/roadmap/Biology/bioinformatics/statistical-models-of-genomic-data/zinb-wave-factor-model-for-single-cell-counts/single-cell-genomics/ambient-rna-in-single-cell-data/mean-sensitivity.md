# Average sensitivity over sampled cells

For a finite set `s` of cells with transcript
counts `N c`, ambient fractions `A c` and ambient success probabilities `pAmb c`, a common
success probability `pCell` of the cells' own transcripts and a level `f`, the average
`(∑_{c ∈ s} sensitivity (N c) (A c) pCell (pAmb c) f) / |s|` (`0` when `s` is empty).

## Sources

- D. J. Kotliar, A. E. Lin, J. Logue et al., Cell 183 (2020) 1383–1401, STAR Methods, "Estimation of the infection receiver operator characteristic", https://doi.org/10.1016/j.cell.2020.10.002.
