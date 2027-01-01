# A variable square plus a nonzero constant is not a square

Let $k$ be a field of characteristic different from $2$, let $t$ be an indeterminate, and let $k(t)$ be the fraction field of $k[t]$. For every nonzero $a\in k$, the element $t^2+a$ is not a square in $k(t)$.

## Depends on

- [Field](../field.md)
- [Fraction classes of an integral domain form a field](../integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [A polynomial sum of rational squares has a polynomial representation of the same length](fixed-length-polynomial-representation.md)
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof

If $t^2+a$ were a square in $k(t)$, the fixed-length representation theorem with one summand would give a polynomial whose square is $t^2+a$. Its degree must be one, so write it as $ut+v$ with $u,v\in k$ and $u\ne0$. The coefficient of $t$ in its square is $2uv$, which must be zero. Since $2u\ne0$, this forces $v=0$, contrary to the constant coefficient $a\ne0$.

## Sources

- Yong Hu, [*The Pythagoras number and the u-invariant of Laurent series fields in several variables*](https://arxiv.org/pdf/1303.1005v2), *Journal of Algebra* **426** (2015), 243–258. In arXiv:1303.1005v2, (2.2)(3), p. 4, invokes the Cassels–Pfister theorem used here with one summand. The coefficient comparison gives the one-square obstruction needed at the endpoints of the two-case bound in (2.2)(5), p. 4.
