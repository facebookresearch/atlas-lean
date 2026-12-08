# Mix Density

Continuous mixture density: `f(t) = Σᵢ aᵢ μᵢ exp(-μᵢ t)` with `μᵢ = 1/λᵢ` (taking
`1/0 = 0`) for `t ≥ 0`, a negative value of the sum being replaced by `0`, and `f(t) = 0` for
`t < 0`, as an extended-nonnegative-valued function of any real weights `aᵢ` and sizes `λᵢ`.
Boitard et al. (2022, Equation 1) write `f` as the density of the pairwise coalescence time at
a random locus, for genome proportions `aᵢ` and relative effective sizes `λᵢ`.

## Sources

- S. Boitard, A. Arredondo, L. Chikhi and O. Mazet, "Heterogeneity in effective size across the genome: effects on the inverse instantaneous coalescence rate (IICR) and implications for demographic inference under linked selection", Genetics 220(3) (2022), Equation 1, https://doi.org/10.1093/genetics/iyac008.
