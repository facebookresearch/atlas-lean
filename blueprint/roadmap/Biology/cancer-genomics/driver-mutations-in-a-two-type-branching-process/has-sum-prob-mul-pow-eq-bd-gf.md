# Generating function of Kendall's law

For death rate `0 ≤ β < 1`, time `t ≥ 0` and
`|s| < 1`, the law `P(Z_t = k) = prob 1 β t k` of the birth–death process with birth rate `1`
started from one cell has generating function `∑_k P(Z_t = k) s^k = bdGF β t s`, where
`bdGF β t s = 1 - (1 - β) / (1 - ξ e^{-(1 - β) t})` and `ξ = (β - s) / (1 - s)`.

## Sources

- M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2, Eqs. (2)–(3); D. G. Kendall, Ann. Math. Statist. 19 (1948) 1–15.
