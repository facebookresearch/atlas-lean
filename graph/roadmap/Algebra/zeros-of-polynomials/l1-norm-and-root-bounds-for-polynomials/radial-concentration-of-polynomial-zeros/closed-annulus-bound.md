# Coefficient bound for the fraction of roots outside a closed annulus

Fix an integer $N\ge1$. Let $P(z)=\sum_{k=0}^{N}a_k z^k$ have complex coefficients with $a_0a_N\ne0$. Define

$$
L_N(P)=\log\!\left(\sum_{k=0}^{N}|a_k|\right)-\frac12\log|a_0|-\frac12\log|a_N|,
$$

using the natural logarithm. For a real parameter $0<\rho<1$, let $\nu_N(\rho)$ count the roots $z$ of $P$, with multiplicity, satisfying

$$
1-\rho\ \le\ |z|\ \le\ \frac{1}{1-\rho}.
$$

Then the proportion of roots outside this closed annulus satisfies

$$
1-\frac{\nu_N(\rho)}{N}\ \le\ \frac{2L_N(P)}{N\rho}.
$$

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), here with complex coefficients and with both endpoint coefficients nonzero.
- [Modulus of a complex number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md) determines which roots lie between the two radial boundaries.
- [Nonconstant complex polynomials have a root](../../real-rooted-polynomials/roots-ne-zero-of-nat-degree-pos.md) gives splitting by repeated linear factorization, and [Sum root Multiplicity eq nat Degree](../../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/sum-root-multiplicity-eq-nat-degree.md) gives the total count $N$ over $\mathbb C$.
- [L1 norm as a sum up to the degree](../l1-norm-eq-sum-range.md) and the [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md) specify the coefficient quantity in formula (5) of the paper.

## Proof depends on

- [Jensen's formula](../../../../Analysis/complex-analysis/entire-functions/value-distribution-and-zeros/jensen-formula.md) on the unit disk relates the mean logarithmic modulus to the roots inside it, with roots on the unit circle contributing zero to the root sum.
- The proof of (7) bounds $|P|$ on the unit circle by the sum of the coefficient moduli, and the [Linear upper bound for $\log(1 - x)$](../../../../Analysis/inequalities/logarithmic-inequalities/elementary-bounds-for-exponentials-and-logarithm/log-one-sub-le-neg.md), applied at $x=\rho$, gives $-\log(1-\rho)\ge\rho$ for the count of roots with $|z|<1-\rho$.
- For (8) the reversed polynomial $z^N P(1/z)$ exchanges the endpoint coefficients and replaces each nonzero root by its reciprocal with the same multiplicity; (9) combines the two strict outside counts.
- [Coefficient bound for roots inside the inner circle](inner-disk-root-count-bound.md)
- [Coefficient bound for roots outside the outer circle](outer-disk-root-count-bound.md)

## Expansion


Equations (7) and (8) of Theorem 4 give the two strict root-count bounds. The remaining proof steps are to make explicit why coefficient reversal preserves the corresponding counts with multiplicity, and to combine the bounds using the partition of the $N$ roots into the two strict exterior regions and the closed annulus, which includes both boundary circles (proof of (8)–(9), arXiv v3, pp. 5–6).

## Sources

- C. P. Hughes and A. Nikeghbali, [*The zeros of random polynomials cluster uniformly near the unit circle*](https://doi.org/10.1112/S0010437X07003302), *Compositio Mathematica* **144** (2008), no. 3, 734–746. Locators for [arXiv:math/0406376v3](https://arxiv.org/abs/math/0406376v3): (1), p. 1; (5), p. 2; Theorem 3, pp. 2–3; Theorem 4 and the proof of (7)–(9), pp. 5–6.
