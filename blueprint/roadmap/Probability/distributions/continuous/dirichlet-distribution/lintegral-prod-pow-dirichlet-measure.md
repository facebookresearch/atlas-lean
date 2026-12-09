# The marginal likelihood is a Dirichlet integral

If `αᵢ > 0` for every
`i : Fin (n + 1)`, then for all counts `c`, integrating the likelihood `∏ᵢ θᵢ ^ cᵢ` of an ordered
sample with counts `c` against the Dirichlet distribution `Dir(α)` gives
`dirichletMarginal α c`. The integral is a lower Lebesgue integral of
`∏ᵢ ENNReal.ofReal (θᵢ) ^ cᵢ`; `Dir(α)` is concentrated on probability vectors
(`ae_dirichletMeasure`).

## Sources

- L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633, <https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model", equation (2), "integrating over all possible distributions".
