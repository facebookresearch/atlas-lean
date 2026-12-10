# Endemic equilibrium of the multigroup adaptive NIMFA model when the row or column sums of `F` exceed `1`, for continuous awareness and positive link creation

**Endemic equilibrium of the multigroup adaptive NIMFA model when the row or column sums of
`F` exceed `1`, for continuous awareness and positive link creation.** Let `p` be parameters of
the model (`Params`) with at least one community, and let `F = (β_ij z^DFE_ij / δ_i)_{i,j}`
(`Params.nextGenMatrix`). If every `f^br_ij` and every `f^cr_ij` is continuous on `[0, 1]³`, every
`f^cr_ij` is positive on `[0, 1]³`, and every row sum of `F` exceeds `1` or every column sum of
`F` exceeds `1`, then there is an equilibrium `(y, z)` (`Params.IsEquilibrium`) with every
prevalence `y_i > 0`.

Derived here, not stated in the source: Theorem 5 of M. A. Achterberg, M. Sensi and S. Sottile,
Chaos 35 (2025) 033127 (numbering of arXiv:2407.17639v3), states the existence of such an
equilibrium under the sum condition alone, which is false for continuous monotone awareness
functions whose link creation vanishes somewhere (see the test file).
