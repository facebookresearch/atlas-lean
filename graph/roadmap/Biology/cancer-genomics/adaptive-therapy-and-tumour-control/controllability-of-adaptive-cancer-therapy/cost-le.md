# Penalized solutions beat every admissible triple

Let `λ ≥ 0` and `ε > 0`. If `(y, g, u)`
solves the penalized Problem (P_ε) and `(y', g', u')` is admissible for Problem (P), then
`J(y, u) ≤ J(y', u')` and the window penalty of `u` is at most `ε J(y', u')`:
`∫_{(0, T)} f₁(s) + ∫_{(t₀, T)} f₂(s) ≤ ε J(y', u')` for `s = drugConcentration M₀ u`.

## Sources

- A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an anti-tumor therapy model*, arXiv:2407.08345 (2024), proof of Theorem 3, inequalities (8), https://doi.org/10.48550/arXiv.2407.08345.
