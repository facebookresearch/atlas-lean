# In genus $1$, $\ell(D) = \deg D$ for $\deg D \ge 1$, from Riemann–Roch

Let `F` be the
function field of a curve over `K` of genus `genusFF K F = 1`, and assume the Riemann–Roch formula
`ℓ(D) - ℓ(W - D) = deg D + 1 - g` for some divisor `W` and all `D`, with `g = genusFF K F` (the
hypothesis `hRR` of `AlgebraicCurve.exists_LPolynomial_of_finite_of_riemannRoch`). Then every
divisor `D` with `deg D ≥ 1` has `ℓ(D) = deg D`.

This is the case `g = 1`, `deg D > 0 = 2g - 2`, of
`AlgebraicCurve.ell_eq_degree_add_one_sub_genusFF_of_riemannRoch`.

## Sources

- J. S. Milne, *Elliptic Curves*, BookSurge Publishers, 2006, author's version (<https://www.jmilne.org/math/Books/ectext6.pdf>), Remark I.4.7, p. 33, and its application to curves of genus $1$, p. 34.
