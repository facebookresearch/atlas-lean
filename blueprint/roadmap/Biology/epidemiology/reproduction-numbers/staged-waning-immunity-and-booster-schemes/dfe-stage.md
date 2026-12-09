# Disease-free stages

`dfeStage n P k = stageRatio n P k * dfeFirst n P` for `k < n`, and
otherwise
`dfeStage n P k = (μ + wane P (n - 1) * stageRatio n P (n - 1) * dfeFirst n P) / outRate n P n`
(real division).

## Sources

- S. Elgart, *A perturbative approach to the analysis of many-compartment models characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 3.2, Eqs. (3.5)–(3.6).
