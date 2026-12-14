# A reduced fraction with polynomial value has constant denominator

Let $K$ be a field, let $x$ and $T$ be indeterminates over $K$, and let $h\in K[x]$ be nonconstant. Let $a,b\in K[T]$ satisfy $b\ne 0$ and $\gcd(a,b)=1$. The expressions $a(h)$ and $b(h)$ denote substitution, and $a(h)/b(h)$ is viewed in the rational function field $K(x)$.

If

$$
\frac{a(h)}{b(h)}\in K[x],
$$

then $b$ is a nonzero constant polynomial. The numerator $a$ may be zero, so the statement includes a zero polynomial value.

## Depends on

- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), over $K$.
- [Lüroth’s theorem and rational function fields](../README.md), for $K(x)$.
- [Bézout’s identity for a greatest common divisor](../../../../RingTheory/factorization-domains/euclidean-domains/bezout.md), for the coprimality hypothesis.

## Proof depends on

- [Coprimality is preserved by polynomial substitution](coprime-substitution.md).
- [Nonconstant rational functions are transcendental over the constants](../nonconstant-transcendental.md), for substitution into the nonzero denominator.
- The nonconstancy-under-substitution step named in Expansion.
- Beals–Wetherell–Zieve, first proof of Theorem 3.1, §3, p. 4 of arXiv:0707.1552v2: the divisibility and constant-denominator argument for the reduced fraction $r=a/b$ in the second paragraph.

## Expansion

The first proof uses that $b(h)$ cannot be constant when both $b$ and $h$ are nonconstant. Provide a dependency page stating and proving the degree formula for composition that justifies this step; the passage uses the step without stating that formula as a separate result.

## Sources

- Robert M. Beals, Joseph L. Wetherell and Michael E. Zieve, [*Polynomials with a common composite*](https://doi.org/10.1007/s11856-009-0105-y), *Israel Journal of Mathematics* **174** (2009), 93–117. First proof of Theorem 3.1, §3, p. 4 of [arXiv:0707.1552v2](https://arxiv.org/pdf/0707.1552v2), the reduced-fraction argument in the second paragraph.
