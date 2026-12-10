# Cumulative infection hazard

For infection times `τ` and colony `j`,
`Λ_j(τ)(t) = ∑_{k ≠ j} ofReal(2 ρ_k a(k, j)) · (t - (τ_k + 1))` in `[0, ∞]`; subtraction is
truncated at `0`, `ofReal` sends negative numbers to `0`, and `t - ⊤ = 0`.

## Sources

- Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769, Definition 2.5.2.
