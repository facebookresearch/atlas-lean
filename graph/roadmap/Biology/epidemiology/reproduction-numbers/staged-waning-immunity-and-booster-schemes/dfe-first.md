# Most-immune disease-free stage

`dfeFirst n P = boost P n / D`, where `D` is the sum of
`outRate n P n * ∑ k ∈ Finset.range n, stageRatio n P k` and
`wane P (n - 1) * stageRatio n P (n - 1)` (real division, so `0` when `D = 0`).

## Sources

- S. Elgart, *A perturbative approach to the analysis of many-compartment models characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 3.2, Eqs. (3.5)–(3.6), with the constant `c` fixed by the normalization `∑_i S_{i,D} = 1`.
