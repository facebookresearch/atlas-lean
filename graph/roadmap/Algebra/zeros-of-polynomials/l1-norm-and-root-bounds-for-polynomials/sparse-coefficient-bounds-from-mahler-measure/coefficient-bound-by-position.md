# Bounding a coefficient by its position among the listed powers

Let $N\ge0$ be an integer. Suppose a nonzero polynomial in one complex variable is written as

$$
P(X)=\sum_{j=0}^{N}c_j X^{m_j},\qquad 0\le m_0<m_1<\cdots<m_N,
$$

where the $m_j$ are integers and $c_j\in\mathbb C$. Let $d=\deg P$, let $a$ be its leading coefficient and let $\alpha_1,\ldots,\alpha_d$ be its roots with multiplicities. Its multiplicative Mahler measure is

$$
M(P)=\exp\!\left(\int_0^1 \log\bigl|P(e^{2\pi i t})\bigr|\,dt\right)
     =|a|\prod_{k=1}^{d}\max\{1,|\alpha_k|\}.
$$

For each $j\in\{0,\ldots,N\}$ one has

$$
|c_j|\le \binom{N}{j}\,M(P).
$$

The binomial coefficient uses the position $j$ of $X^{m_j}$, counting from zero, not the exponent $m_j$. There is no requirement that $m_0=0$ or that all the listed coefficients be nonzero. For $N=0$ the sole term has measure $|c_0|$.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), here over $\mathbb C$, for the coefficient indexed by a power of $X$.
- [Logarithmic Mahler measure](../../../../NumberTheory/heights-mahler-measure/multivariable-mahler-measure/logarithmic-mahler-measure.md), restricted to one variable. In equation (1.2) of Akhtari–Vaaler the exponential of that mean, not the mean itself, is $M(P)$; the root product uses [Jensen's formula](../../../../Analysis/complex-analysis/entire-functions/zeros-of-entire-functions/jensen-s-formula/jensen-formula.md).
- $\binom{N}{j}$ is the ordinary binomial coefficient, the number of $j$-element subsets of an $N$-element set.

## Proof depends on

- Akhtari–Vaaler, §2 (v1, p. 4): removing the lowest listed power of $X$ leaves the measure unchanged. With $m_0=0$, the reversal $Q(X)=X^{m_N}P(1/X)$ has the same measure as $P$.
- Mahler’s derivative inequality, as used in (2.5) (v1, p. 4), bounds the measures of the derivatives of $P$ and $Q$ by $m_N M(P)$. The authors apply induction on the number of listed terms, treating the monomial and binomial cases first.
- [Pascal's rule for binomial coefficients](../../../../NumberTheory/linear-recurrences/fibonacci-lucas-numbers/binomial-sums-of-fibonacci-and-lucas-numbers/choose-succ-int.md) combines the two coefficient bounds in (2.6)–(2.8) (v1, p. 5).

## Expansion

Differentiating $P$ weights the coefficient at position $j$ by $m_j$. Differentiating the reversal weights the same coefficient by $m_N-m_j$. Adding the estimates makes the total weight $m_N$, independent of the position, while the two binomial factors add to $\binom{N}{j}$.

## Sources

- S. Akhtari and J. D. Vaaler, [*Lower bounds for Mahler measure that depend on the number of monomials*](https://doi.org/10.1142/S1793042119500805), *International Journal of Number Theory* **15** (2019), no. 7, 1425–1436. Locators for [arXiv:1810.12413v1](https://arxiv.org/pdf/1810.12413v1): measure (1.2) and Mahler’s earlier degree-indexed bound (1.3), p. 1; Theorem 1.1 with (1.4)–(1.6), p. 2; proof, pp. 4–5. The authors credit Dobrowolski and Smyth with an earlier estimate depending on the number of monomials (p. 2).
