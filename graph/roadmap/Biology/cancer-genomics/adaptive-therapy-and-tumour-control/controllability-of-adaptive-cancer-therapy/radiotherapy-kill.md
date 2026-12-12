# Radiotherapy kill rate

For radiobiology parameters `μ, ν`, a set `therapy` of treatment
times and a dose distribution `Dose(x, t)` (`dose t x`), the loss term of the tumour model is the
probability of death during therapy and zero outside it:
`R(x, t) = 1 − S(μ, ν, Dose(x, t))` for `t ∈ therapy` and `R(x, t) = 0` for `t ∉ therapy`, where
`S` is `survivalFraction`.

## Sources

- M. Chugunova, H. Ji, R. Taranets, N. Vasylyeva, *Analysis of a radiotherapy model for brain tumors*, arXiv:2409.17903v1 (2024), Section 1, definition of `R(x, t)`.
