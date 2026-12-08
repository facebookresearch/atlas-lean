# Linear–quadratic survival fraction

For radiobiology parameters `μ, ν` and a radiation
dose `D` (in gray), the probability that a tumour cell survives the dose is
`S(μ, ν, D) = exp(−E)`, where `E = μ D + ν D²` is the linear–quadratic radiation effect. The
source fixes the ratio `μ / ν = 10` Gy, so that `ν = μ / 10` for doses in gray; the definition
keeps `μ` and `ν` separate and imposes no sign condition.

## Sources

- M. Chugunova, H. Ji, R. Taranets, N. Vasylyeva, *Analysis of a radiotherapy model for brain tumors*, arXiv:2409.17903v1 (2024), Section 1, `E = µ Dose + ν Dose²` and `S = exp(−E)`.
