# Interlacing from positive nearest-neighbor recurrence coefficients

Let $r\ge 1$ and consider type II multiple orthogonal polynomials for $r$ distinct positive Borel measures $\mu_1,\ldots,\mu_r$ on the real line, with densities relative to a common measure. Assume every multi-index $\boldsymbol n=(n_1,\ldots,n_r)$ of nonnegative integers is normal: there is a unique monic polynomial $P_{\boldsymbol n}$ of degree $N=\sum_j n_j$ satisfying

$$
\int_{\mathbb R} x^\ell P_{\boldsymbol n}(x)\,d\mu_j(x)=0
\qquad(1\le j\le r,\quad 0\le\ell<n_j).
$$

Assume that the zeros of these polynomials are real and simple. Write $\boldsymbol e_j$ for the $j$-th unit vector. In the nearest-neighbor recurrences, $P_{\boldsymbol 0}=1$, and an index with any negative component denotes the zero polynomial. For $1\le k\le r$ the recurrence is

$$
xP_{\boldsymbol n}(x)=P_{\boldsymbol n+\boldsymbol e_k}(x)+b_{\boldsymbol n,k}P_{\boldsymbol n}(x)+\sum_{j=1}^r a_{\boldsymbol n,j}P_{\boldsymbol n-\boldsymbol e_j}(x).
$$

Suppose $a_{\boldsymbol n,j}>0$ for every $\boldsymbol n$ and every $j$ with $n_j>0$. For each $k$, list the zeros $x_1<\cdots<x_N$ of $P_{\boldsymbol n}$ and $y_1<\cdots<y_{N+1}$ of $P_{\boldsymbol n+\boldsymbol e_k}$. Then $y_i<x_i<y_{i+1}$ for all $1\le i\le N$.

## Depends on

- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) and [Real-rooted polynomials](../../zeros-of-polynomials/real-rooted-polynomials/is-real-rooted.md), for the monic family and its real zeros; simplicity is a separate hypothesis.
- [Absolute continuity of a vector measure with respect to another](../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/absolute-continuity-of-measures/absolutely-continuous.md), for the measure setup in §1.1 (v1, p. 2).
- Haneczok–Van Assche, (2), (5) and the conventions preceding Theorem 2.2 (v1, pp. 2, 4, 10), for normal indices and the coefficients of the type II nearest-neighbor recurrences.

## Proof depends on

- Haneczok–Van Assche, proof of Theorem 2.2 (v1, pp. 10–11): at a zero of $P_{\boldsymbol n}$ the term containing $b_{\boldsymbol n,k}$ vanishes. By induction, the active backward neighbors have the same nonzero sign there; their positive coefficients preserve that sign in the sum.
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md), applied to the alternating signs at successive zeros and the end signs of the monic polynomial (v1, pp. 10–11).
- [A polynomial over an integral domain has at most as many roots as its degree](../../zeros-of-polynomials/card-roots-le-degree.md), for exhausting the degree after locating a zero in each inner and outer interval.

## Expansion

Formalize the positive-coefficient criterion of Theorem 2.2 for every direction in the multi-index.

## Sources

- Maciej Haneczok and Walter Van Assche, [*Interlacing properties of zeros of multiple orthogonal polynomials*](https://doi.org/10.1016/j.jmaa.2011.11.077), *Journal of Mathematical Analysis and Applications* **389** (2012), no. 1, 429–438. Locators for [arXiv:1108.3917v1](https://arxiv.org/abs/1108.3917v1): interlacing convention (1), p. 1; type II conditions (2), p. 2; nearest-neighbor recurrence (5), p. 4; index conventions, Theorem 2.2 and proof, pp. 10–11.
