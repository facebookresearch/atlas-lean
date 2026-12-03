# Oesterlé's Euler factors with vanishing high coefficients

Let `p` be a prime and let
`α_p, β_p, α'_p, β'_p` be complex numbers with `|α'_p|, |β'_p| ≤ √p` (Oesterlé's condition (C2) for
the denominator). Let `c_k` be the coefficient of `X^k` in the power series
`(1 + α_p X)(1 + β_p X)(1 + α'_p X)⁻¹(1 + β'_p X)⁻¹` (`eulerFactorCoeff`). For `Re s > 1/2`,
Oesterlé's Euler factor `G_p` (`eulerFactor`) satisfies:
* if `c_k = 0` for every `k ≥ 1`, then `G_p(s) = 1`;
* if `c_k = 0` for every `k ≥ 3`, then there are `a` and `b`, each one of `α_p`, `β_p` or `0`, with
  `G_p(s) = (1 + a p^{-s})(1 + b p^{-s})` for every `s` with `Re s > 1/2`.

## Sources

- J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, §3, conditions (C1) and (C2) (p. 314), as used in §3.5 (pp. 318–319): the step from the vanishing coefficients to the shape of `G_p`.
