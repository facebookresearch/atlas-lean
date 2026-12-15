# A reduced fraction with polynomial value has constant denominator

Let $K$ be a [field](../../../../Algebra/rings-and-fields/field.md), let $x$ and $T$ be indeterminates over $K$, and let $h\in K[x]$ be nonconstant. Let $a,b\in K[T]$ satisfy $b\ne 0$ and $\gcd(a,b)=1$. The expressions $a(h)$ and $b(h)$ denote substitution, and $a(h)/b(h)$ is viewed in the rational function field $K(x)$.

If

$$
\frac{a(h)}{b(h)}\in K[x],
$$

then $b$ is a nonzero constant [polynomial](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md). The numerator $a$ may be zero, so the statement includes a zero polynomial value.

## Depends on

- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)

## Proof depends on

- [Coprimality is preserved by polynomial substitution](coprime-substitution.md)
- [Nonconstant rational functions are transcendental over the constants](../nonconstant-transcendental.md)

## Expansion

- Prove that $\deg u(h)=\deg u\cdot\deg h$ for nonconstant $u\in K[T]$ and $h\in K[x]$ (used without proof in the first proof of Theorem 3.1, §3, p. 4 of arXiv:0707.1552v2).
- Define the rational function field $K(x)$ in an indeterminate $x$ over a field $K$ (used without definition in Beals–Wetherell–Zieve, §1, p. 1 of arXiv:0707.1552v2).

## Sources

- Robert M. Beals, Joseph L. Wetherell and Michael E. Zieve, [*Polynomials with a common composite*](https://doi.org/10.1007/s11856-009-0105-y), *Israel Journal of Mathematics* **174** (2009), 93–117. First proof of Theorem 3.1, §3, p. 4 of [arXiv:0707.1552v2](https://arxiv.org/pdf/0707.1552v2), the reduced-fraction argument in the second paragraph.
