# Jacobian of the attitude-switching model at the disease-free state

The block lower
triangular matrix `[[F - V, 0], [C, D]]` with `F = newInfections p`, `V = transitions p`,
`C = couplingBlock p` and `D = uninfectedBlock p`, indexed by `Fin 2 ⊕ Fin 4`.

## Sources

- Jiang et al., arXiv:2405.03931v2 (2024), Appendix A, Eq. (30) (there in scaled coordinates).
