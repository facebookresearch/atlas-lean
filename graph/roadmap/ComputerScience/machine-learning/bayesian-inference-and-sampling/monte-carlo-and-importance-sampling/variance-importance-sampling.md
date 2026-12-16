# Variance importance Sampling

CDIS P.V, id 100: the variance of one importance sampling term under the density `g` is
`∫ (h f)² / g - (E_f[h])²`; only the first term depends on `g`, which is the quantity minimised
in `isMinOn_optimal_density` (with `a = |h f|`).
