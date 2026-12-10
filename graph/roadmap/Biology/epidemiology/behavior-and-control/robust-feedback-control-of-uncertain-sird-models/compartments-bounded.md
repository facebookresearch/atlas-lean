# Bounds on the other counts in the gain window

For bounds `B`, rate sequences `δ v d`
with `InRanges B δ v d`, initial counts `S₀` and `I₀ > 0`, a gain `K` with
`B.δmax / B.vmin < K < (1 - B.dmax) / B.vmax` and every day `k`, writing
`c = B.vmin * K - B.δmax > 0`, the counts of `trajectory δ v d K S₀ I₀` satisfy
`S₀ - B.δmax * I₀ / c ≤ S(k) ≤ S₀`, `0 ≤ R(k) ≤ B.vmax * K * I₀ / c` and
`0 ≤ D(k) ≤ B.dmax * I₀ / c`.

## Sources

- C.-H. Hsieh, "On control of epidemics with application to COVID-19", arXiv:2011.00790 (2020), Lemmas 4.3 and 4.4 and their proofs. https://doi.org/10.48550/arXiv.2011.00790
