# Coprimality is preserved by polynomial substitution

Let $K$ be a field, let $x$ and $T$ be indeterminates over $K$, let $h\in K[x]$ be nonconstant, and let $a,b\in K[T]$ satisfy $\gcd(a,b)=1$. Here $a(h)$ and $b(h)$ denote polynomial substitution. Then

$$
\gcd(a(h),b(h))=1.
$$

The hypothesis allows either $a$ or $b$ to be zero; it excludes the pair $a=b=0$.

## Depends on

- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), over $K$.
- [Bézout’s identity for a greatest common divisor](../../../../RingTheory/factorization-domains/euclidean-domains/bezout.md), for coprimality in $K[T]$ and $K[x]$.

## Proof depends on

- [Bézout’s identity for a greatest common divisor](../../../../RingTheory/factorization-domains/euclidean-domains/bezout.md).
- Beals–Wetherell–Zieve, first proof of Theorem 3.1, §3, p. 4 of arXiv:0707.1552v2: substitution in a polynomial linear combination equal to $1$.

## Sources

- Robert M. Beals, Joseph L. Wetherell and Michael E. Zieve, [*Polynomials with a common composite*](https://doi.org/10.1007/s11856-009-0105-y), *Israel Journal of Mathematics* **174** (2009), 93–117. First proof of Theorem 3.1, §3, p. 4 of [arXiv:0707.1552v2](https://arxiv.org/pdf/0707.1552v2), the coprimality assertion for the substituted numerators and denominators and its use for the reduced fraction in the second paragraph.
