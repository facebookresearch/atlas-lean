# When squaring the variable makes an irreducible quadratic reducible

Let $c,d\in\mathbb Z$ with $d>0$. Set

$$
f(x)=x(x+d)+c,\qquad F(x)=f(x^2)=x^4+dx^2+c.
$$

All factorizations below are over $\mathbb Q$: reducibility means that the polynomial is a product of two polynomials of positive degree in $\mathbb Q[x]$.

1. The quadratic $f$ is reducible if and only if there is an integer $r$ such that $c=-r(r+d)$.
2. The quadratic $f$ is irreducible **and** the quartic $F$ is reducible if and only if there is a positive integer $s$ such that

$$
s^2\equiv d\pmod{2}\qquad\text{and}\qquad c=\left(\frac{s^2+d}{2}\right)^2.
$$

The second test concerns loss of irreducibility under substitution. It does not characterize reducibility of $F$ without the condition on $f$.

## Depends on

- [Polynomials in one variable over a semiring](../univariate-polynomial-arithmetic/polynomial-ring.md), for the integer polynomials and their factorizations after extending coefficients to $\mathbb Q$.
- [Irreducible elements in a monoid](../../divisibility-and-gcd/irreducible-elements.md), applied in $\mathbb Q[x]$, whose units are the nonzero constants.

## Proof depends on

- [Field theory reading route](../../../FieldTheory/extensions-and-closure/field-theory-reading-route.md), §1 for the minimal polynomial of a root and the degree of the field it generates.
- [Integrality via the coefficients of the minimal polynomial](../../../FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/is-integral-iff-coeff-mem-range.md), over $\mathbb Z\subset\mathbb Q$, for integrality of the coefficients of the monic factors.

Jones–Lamarche, Proposition 3.1 (p. 456), gives the integer-root test at $m=2$. For the quartic, use the composition criterion recalled in Theorem 2.1 (p. 455): for irreducible $f$ with root $\alpha$, reducibility of $f(x^2)$ is equivalent to reducibility of $x^2-\alpha$ over $\mathbb Q(\alpha)$. In the reducible-quartic case write $\alpha=\beta^2$ in that field; the linear factors $x\pm\beta$ then give the two quadratic norm factors in (3-1)–(3-2).

## Expansion

Supply the integer-root test for the monic quadratic and the conjugate-factor calculation in Jones–Lamarche, Theorem 3.2, equations (3-1)–(3-3). The latter must account for both the parity condition on $s$ and the exclusion of $s=0$.

## Sources

- Lenny Jones and Alicia Lamarche, [*The irreducibility of polynomials related to a question of Schur*](https://doi.org/10.2140/involve.2016.9.453), *Involve* **9** (2016), no. 3, 453–464, Theorem 3.2(1)–(2), [printed p. 457](https://msp.org/involve/2016/9-3/involve-v9-n3-p09-s.pdf); the convention on reducibility is on p. 453 and $F(x)=f(x^2)$ is defined on p. 454.
