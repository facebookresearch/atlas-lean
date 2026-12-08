# Usage fit of a cell

For rows `H : Option K → J → ℝ` and a count vector `x : J → ℝ`, a
usage `u : Option K → ℝ` is a fit when `0 ≤ u` and `u` minimizes
`ConsensusNMF.residual H x u = ∑ⱼ (xⱼ − ∑ₖ uₖ Hₖⱼ)²` over all `u' ≥ 0`.

## Sources

- D. J. Kotliar, A. E. Lin, J. Logue et al., Cell 183 (2020) 1383–1401, STAR Methods, "Detection of EBOV infected cells", https://doi.org/10.1016/j.cell.2020.10.002.
