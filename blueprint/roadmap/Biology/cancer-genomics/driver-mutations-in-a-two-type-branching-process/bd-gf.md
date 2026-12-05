# Generating function of the birth–death process

For birth rate `1` and death rate `β`,
`bdGF β t s = 1 - (1 - β) / (1 - ξ e^{-(1 - β) t})` with `ξ = xi β s`; by Lean's convention
`x / 0 = 0` its value is `1` where the denominator vanishes.

## Sources

- M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2, Eq. (2).
