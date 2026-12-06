# Exact Origin PMF

The exact founder-origin law of a gamete produced in meiosis of generation `T - 1` when
`T - t = 2`, as an explicit finite pmf on founder-origin sequences `Fin (n + 1) → Fin S × Fin 2`
over `n + 1` loci: choose an ordered parental pair uniformly among the `S` same-pair ordered founder
pairs (equivalently: choose a mated pair uniformly, then random parental roles), then run the
progeny's two parental meioses and the gamete's own meiosis, each switching between the two
available haplotypes independently with probability `r l` per gap (the `meiosisWeight` chain). The
gamete then comes straight from the single progeny of the mated pair. This is the exact biological
founder-origin process, explicitly separate from the approximating sampling process
`lookaheadPathPMF`.
