# Sensitivity of the call

For `N` transcripts, ambient fraction `A`, success
probabilities `pCell` for the cell's own transcripts and `pAmb` for its ambient ones, and a
level `f`, the mass that the convolution
`Bin(N - ambientReads N A, pCell) ∗ Bin(ambientReads N A, pAmb)` gives to the counts greater
than `infectionThreshold N pAmb f`.

## Sources

- D. J. Kotliar, A. E. Lin, J. Logue et al., Cell 183 (2020) 1383–1401, STAR Methods, "Estimation of the infection receiver operator characteristic", https://doi.org/10.1016/j.cell.2020.10.002.
