# Identifying a gcd with a square-free modulus from zero Chinese remainder coordinates

Let $F$ be a [field](../../../Algebra/rings-and-fields/field.md), let $f = f_1 \cdots f_r \in F[X]$ be a monic square-free [polynomial](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) factored as the product of distinct monic irreducibles $f_1, \dots, f_r$, and let $\theta \colon F[X]/(f) \to \prod_{i=1}^r F[X]/(f_i)$ be the [Chinese remainder isomorphism](../../../RingTheory/ideals-and-constructions/chinese-remainder-theorem-for-polynomial-quotien/quotient-inf-alg-equiv-pi-quotient.md). Let $\alpha \in F[X]/(f)$ have coordinate tuple $\theta(\alpha) = (\alpha_1, \dots, \alpha_r)$, and let $h \in F[X]$ be any polynomial representing $\alpha$ modulo $f$ (in particular, the unique representative of degree below $\deg(f)$, allowing $h = 0$). Then the monic greatest common divisor of $h$ and $f$ is

$$
\gcd(h, f) = \prod_{\substack{1 \le i \le r \\ \alpha_i = 0}} f_i.
$$

In particular, $\gcd(h, f) = 1$ if and only if $\alpha_i \ne 0$ for every $i$, $\gcd(h, f) = f$ if and only if $\alpha_i = 0$ for every $i$, and $\gcd(h, f)$ is a nontrivial factor of $f$ (neither $1$ nor $f$) if and only if at least one $\alpha_i$ is zero and at least one $\alpha_j$ is nonzero.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Quotient ring of a commutative ring by an ideal](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Chinese remainder theorem as an algebra isomorphism](../../../RingTheory/ideals-and-constructions/chinese-remainder-theorem-for-polynomial-quotien/quotient-inf-alg-equiv-pi-quotient.md)

## Proof depends on

None.

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2 (16 June 2008), §20.4.2, pp. 532 and 536.
