# The gain window does not bound the reproduction ratio

For bounds `B` with
`0 < B.δmax` and `B.δmax < B.vmin * (1 - B.dmax) / B.vmax`, and initial counts `I₀ > 0` and
`S₀ > I₀ * B.δmax`, the constant rates `δ = B.δmax`, `v = B.vmin`, `d = 0` stay in the ranges
of `B`, and some gain `K` with `B.δmax / B.vmin < K < (1 - B.dmax) / B.vmax` gives
`1 < reproductionRatio (δ 0) (v 0) (d 0) K S(0) I(0)` for the day-`0` counts of
`trajectory δ v d K S₀ I₀`.

## Sources

- C.-H. Hsieh, "On control of epidemics with application to COVID-19", arXiv:2011.00790 (2020), Section 2.1, remark on the epidemiology model, and Theorem 4.2. https://doi.org/10.48550/arXiv.2011.00790
