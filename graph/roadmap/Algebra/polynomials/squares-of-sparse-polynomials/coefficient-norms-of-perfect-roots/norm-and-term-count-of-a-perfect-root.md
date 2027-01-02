# Norm and term-count bounds for an integer polynomial root

For $g(X)=\sum_j g_j X^j\in\mathbb Z[X]$, let $\tau(g)=\#\{j:g_j\ne0\}$. Use the coefficient norms

$$
\|g\|_1=\sum_j |g_j|,\qquad \|g\|_2=\left(\sum_j |g_j|^2\right)^{1/2}.
$$

Let $f,h\in\mathbb Z[X]$ and suppose $f=h^r$ for an integer $r\ge2$, with $\tau(f)\ge2$. Then

$$
\|h\|_2\le \|f\|_1^{1/r}.
$$

The exponent and the number of terms of the root satisfy

$$
r\le 2\log_2\|f\|_1,\qquad \tau(h)\le\|f\|_1^{2/r}.
$$

Here $h$ is a polynomial whose $r$th power is $f$, not a zero of $f$. The logarithm has base two, and $r$ need not be prime.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md), specialized to integer coefficients, for the coefficient sequence and the power $h^r$.
- [L1 norm as a sum over the support](../../../zeros-of-polynomials/l1-norm-and-root-bounds-for-polynomials/l1-norm-def.md), with the usual absolute value. The same support is counted by $\tau$, without weighting its elements.
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md), for $\|h\|_2$ and the exponents $1/r$ and $2/r$; the bases are nonnegative.
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md), with $\log_2 x=\log x/\log 2$; here $\|f\|_1\ge2$.

## Proof depends on

- [Roots-of-unity filter](../../../../NumberTheory/exponential-sums/roots-filter.md), for the coefficient Parseval identity at a primitive $p$th root of unity with $p>\deg f$, as used in Theorem 2.9 (v2, pp. 9–10).
- Theorem 2.9 and Corollary 2.10 (v2, pp. 9–10) use the triangle inequality on the unit circle and the fact that each nonzero integer coefficient has absolute value at least one.

## Expansion

Formalize the coefficient-norm estimate of Theorem 2.9 and then the exponent and support bounds of Corollary 2.10, keeping $\tau(f)\ge2$ explicit.

## Sources

- M. Giesbrecht and D. S. Roche, [*Detecting lacunary perfect powers and computing their roots*](https://doi.org/10.1016/j.jsc.2011.08.006), *Journal of Symbolic Computation* **46** (2011), no. 11, 1242–1259. Locators for [arXiv:0901.1848v2](https://arxiv.org/pdf/0901.1848v2): §1, p. 2, for sparsity and the standing assumption $\tau(f)\ge2$; §2.4, Theorem 2.9 and its proof, pp. 9–10, and Corollary 2.10, p. 10.
