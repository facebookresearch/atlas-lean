# Without link breaking at zero prevalence, the next-generation matrix of the multigroup adaptive NIMFA model is `(β_ij / δ_i)`

**Without link breaking at zero prevalence, the next-generation matrix of the multigroup
adaptive NIMFA model is `(β_ij / δ_i)`.** Let `p` be parameters of the model (`Params`). If
`f^br_ij(0) = 0` for all `i, j`, then the next-generation matrix
`F = (β_ij z^DFE_ij / δ_i)_{i,j}` (`Params.nextGenMatrix`) equals `(β_ij / δ_i)_{i,j}`, since every
`z^DFE_ij = 1`.

## Sources

- M. A. Achterberg, M. Sensi and S. Sottile, "A minimal model for multigroup adaptive SIS epidemics", Chaos 35 (2025) 033127, Section 3.3 (numbering of arXiv:2407.17639v3).
