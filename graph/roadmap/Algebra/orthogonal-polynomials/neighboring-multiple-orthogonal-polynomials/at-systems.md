# Interlacing for an AT system of measures

Let $r\ge 1$ and let $\mu_1,\ldots,\mu_r$ be distinct positive Borel measures on $[a,b]$. Write $d\mu_j=w_j\,d\mu$, where $\mu$ is a common positive Borel measure on $[a,b]$ whose support contains infinitely many points, and each density $w_j$ is continuous on $[a,b]$. Assume that the measures form an AT system on $[a,b]$: at every multi-index $\boldsymbol m=(m_1,\ldots,m_r)$ of nonnegative integers, the weighted monomials form a Chebyshev system on $[a,b]$. The list consists of $x^\ell w_j(x)$ for $1\le j\le r$ and $0\le\ell<m_j$: its evaluation matrix at any $|\boldsymbol m|=\sum_j m_j$ distinct points of $[a,b]$ is nonsingular.

For $\boldsymbol n=(n_1,\ldots,n_r)$ with nonnegative integer components, let $P_{\boldsymbol n}$ be the monic type II multiple orthogonal polynomial of degree $N=\sum_j n_j$. Its defining conditions are

$$
\int_{[a,b]} x^\ell P_{\boldsymbol n}(x)\,d\mu_j(x)=0
\qquad(1\le j\le r,\quad 0\le\ell<n_j).
$$

Fix $1\le k\le r$ and let $\boldsymbol e_k$ be the $k$-th unit vector. Write $x_1<\cdots<x_N$ for the zeros of $P_{\boldsymbol n}$ and $y_1<\cdots<y_{N+1}$ for those of $P_{\boldsymbol n+\boldsymbol e_k}$. These zeros are real and simple, and $y_i<x_i<y_{i+1}$ for every $1\le i\le N$.

## Depends on

- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) and [Real-rooted polynomials](../../zeros-of-polynomials/real-rooted-polynomials/is-real-rooted.md), here for monic real polynomials and their ordered zeros.
- [Absolute continuity of a vector measure with respect to another](../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/absolute-continuity-of-measures/absolutely-continuous.md), for the common reference measure; the AT hypothesis concerns its chosen densities.
- Haneczok–Van Assche, (2) and the AT-system definition preceding Theorem 2.1 (v1, pp. 2, 6), for the type II moment conditions and the weighted Chebyshev system.

## Proof depends on

- Haneczok–Van Assche, discussion before Theorem 2.1 (v1, p. 6), for the reality and simplicity of the zeros in an AT system.
- The sign-change property of the Chebyshev evaluation determinant (Kershaw's Property (P), as used on v1, pp. 6–7): together with orthogonality it excludes a double real zero of any nonzero linear combination of the two neighbors.
- [Wronskian of a finite family of polynomials](../../polynomials/univariate-polynomial-arithmetic/polynomial-wronskians/polynomial-wronskian.md), for the determinant of the two neighbors and their derivatives in (9). Its sign gives alternating nonzero values of the larger-degree polynomial at the smaller one's zeros (v1, pp. 7–8).
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md) and [A polynomial over an integral domain has at most as many roots as its degree](../../zeros-of-polynomials/card-roots-le-degree.md), for locating the zeros between sign changes and on the two outer intervals (v1, p. 8).

## Expansion

Formalize the AT-system hypothesis and the strict inequalities for each neighboring pair in Theorem 2.1.

## Sources

- Maciej Haneczok and Walter Van Assche, [*Interlacing properties of zeros of multiple orthogonal polynomials*](https://doi.org/10.1016/j.jmaa.2011.11.077), *Journal of Mathematical Analysis and Applications* **389** (2012), no. 1, 429–438. Locators for [arXiv:1108.3917v1](https://arxiv.org/abs/1108.3917v1): (1), p. 1; (2), p. 2; Theorem 2.1 and its proof, pp. 6–8. The authors present this result as a synthesis of work by Kershaw and by Fidalgo Prieto, Illán and López Lagomasino, as recalled in §2.
