# Geometric decay of the infected count in the gain window

For bounds `B`, rate
sequences `δ v d` with `InRanges B δ v d`, initial counts `S₀` and `I₀ > 0`, a gain `K` with
`B.δmax / B.vmin < K < (1 - B.dmax) / B.vmax` and every day `k`, the infected count of
`trajectory δ v d K S₀ I₀` satisfies `I(k) ≤ I₀ * (1 + B.δmax - B.vmin * K) ^ k`, where
`0 ≤ 1 + B.δmax - B.vmin * K < 1`.

## Sources

- C.-H. Hsieh, "On control of epidemics with application to COVID-19", arXiv:2011.00790 (2020), Lemma 4.1 (i) and Theorem 4.2. https://doi.org/10.48550/arXiv.2011.00790
