# A rational function representation of minus one descends to constants

Let $k$ be a field of characteristic different from two, let $t$ be an indeterminate, and let $k(t)$ be the fraction field of $k[t]$. For every positive integer $n$, if there are $r_1,\ldots,r_n\in k(t)$ with $-1=r_1^2+\cdots+r_n^2$, then there are $c_1,\ldots,c_n\in k$ with $-1=c_1^2+\cdots+c_n^2$. Zero terms are allowed.

## Depends on

- [Field](../field.md)
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Fraction classes of an integral domain form a field](../integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)
- [Finite sums of squares](../sums-of-squares-and-orderable-fields/sum-of-squares.md)

## Proof depends on

- [Every element of the fraction field is a quotient of embedded elements](../integral-domains-and-fields-of-fractions/quotients-of-embedded-domain-elements.md)

## Remarks

For a direct proof, choose a common nonzero denominator $q\in k[t]$ and write $r_i=p_i/q$ with $p_i\in k[t]$ for $1\le i\le n$. Then $q^2+p_1^2+\cdots+p_n^2=0$. Let $d$ be the largest degree among the nonzero polynomials in this list of denominators and numerators. The coefficients of $t^d$ in $q,p_1,\ldots,p_n$ are not all zero, and their squares sum to zero by comparison of the coefficients of $t^{2d}$. Divide by the square of one nonzero coefficient and move its normalized square to the other side. The remaining $n$ squares sum to $-1$ in $k$.

This comparison for $-1$ is distinct from the [comparison of Pythagoras numbers](polynomial-denominators.md), which concerns all sums of squares.

## Sources

- Yong Hu, [*The Pythagoras number and the u-invariant of Laurent series fields in several variables*](https://arxiv.org/pdf/1303.1005v2), *Journal of Algebra* **426** (2015), 243–258. In arXiv:1303.1005v2, the statement is the fixed-length consequence of the definition in (2.1), p. 3, and $s(k(t))=s(k)$ in the first display of (2.2)(5), p. 4.
