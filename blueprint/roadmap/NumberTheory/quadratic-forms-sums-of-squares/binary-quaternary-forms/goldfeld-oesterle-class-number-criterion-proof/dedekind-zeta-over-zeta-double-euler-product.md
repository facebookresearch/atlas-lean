# Euler product of $\zeta_K(s)/\zeta(2s)$ for a quadratic field

Let $K$ be a quadratic field of discriminant $D$, let $\zeta_K$ be its Dedekind zeta function and let
$\chi$ be the [quadratic Dirichlet character](../../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/quadratic-dirichlet-character.md)
of $D$, $\chi(n) = \left(\frac{D}{n}\right)$. For $\operatorname{Re} s > 1$,

$$\frac{\zeta_K(s)}{\zeta(2s)} = \prod_p \frac{1 + p^{-s}}{1 - \chi(p) p^{-s}},$$

the product over the primes converging absolutely.

This is the first equality of Oesterlé's (1.3.2), stated there for an imaginary quadratic field.

The argument: by the [factorization](../../../zeta-l-functions/dirichlet-l-functions/dedekind-zeta-quadratic-field-factorization.md)
$\zeta_K(s) = \zeta(s) L(s, \chi)$ and the Euler products of $\zeta(s)$, $\zeta(2s)$ and $L(s, \chi)$, absolutely
convergent for $\operatorname{Re} s > 1$ ($\chi$ being completely multiplicative), the quotient is
$\prod_p (1 - p^{-2s})(1 - p^{-s})^{-1}(1 - \chi(p) p^{-s})^{-1}$, and $1 - p^{-2s} = (1 - p^{-s})(1 + p^{-s})$. The Euler
products are in Mathlib, which has no ATLAS pages for them: `riemannZeta_eulerProduct_tprod` for $\zeta$ and
`DirichletCharacter.LSeries_eulerProduct_tprod` for $L(s, \chi)$.

## Depends on

- [Quadratic Dirichlet character of a fundamental discriminant](../../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/quadratic-dirichlet-character.md), for $\chi$
- [Dedekind zeta function of a quadratic field as $\zeta(s) L(s, \chi_D)$](../../../zeta-l-functions/dirichlet-l-functions/dedekind-zeta-quadratic-field-factorization.md), for $\zeta_K$

## Proof depends on

- [Dedekind zeta function of a quadratic field as $\zeta(s) L(s, \chi_D)$](../../../zeta-l-functions/dirichlet-l-functions/dedekind-zeta-quadratic-field-factorization.md), for $\zeta_K(s) = \zeta(s) L(s, \chi)$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §1.1 (p. 311) for $\zeta_K(s) = \zeta(s) L(s, \chi)$, and the first equality of (1.3.2) (§1.3, p. 312), for an imaginary quadratic field, [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
