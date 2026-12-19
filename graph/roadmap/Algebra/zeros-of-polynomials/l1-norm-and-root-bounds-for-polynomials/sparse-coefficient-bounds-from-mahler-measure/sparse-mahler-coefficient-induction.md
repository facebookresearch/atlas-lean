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
- [Multiplicative Mahler measure of a complex polynomial](multiplicative-measure-on-the-circle.md)
- [Jensen's formula](../../../../Analysis/complex-analysis/entire-functions/value-distribution-and-zeros/jensen-formula.md) for the root-product expression.
- $\binom{N}{j}$ counts the $j$-element subsets of an $N$-element set.

## Proof depends on

- [Mahler measure of a product](measure-of-a-product.md)
- [Logarithmic Mahler measure of a monomial](logarithmic-mean-of-a-monomial.md)
- [Mahler measure of a linear expression](measure-of-a-linear-expression.md)
- [Coefficient reflection with a prescribed upper index](reflection-through-a-listed-exponent.md)
- [Evaluating a reflected polynomial at an inverse](reflection-at-an-inverse.md)
- [Reversing an interval by reflection](reflection-of-an-interval-integral.md)
- The formal derivative on $\mathbb C[X]$, the $\mathbb C$-linear map with $\bigl(\sum_{r\ge0}a_rX^r\bigr)'=\sum_{r\ge1}r\,a_rX^{r-1}$.
- [Formal derivative of a coefficient times a power](derivative-of-a-single-term.md)
- [Formal differentiation of a finite sum](derivative-of-a-finite-sum.md)
- [Binomial coefficients at complementary indices](binomial-coefficients-at-complementary-indices.md)
- Mahler’s derivative inequality for a complex polynomial of positive degree, as in Theorem 5.1 of Queffélec and Zarouf.
- [Pascal's rule for binomial coefficients](../../../../NumberTheory/linear-recurrences/fibonacci-lucas-numbers/binomial-sums-of-fibonacci-and-lucas-numbers/choose-succ-int.md)

## Expansion

Follow the induction on listed positions in Akhtari and Vaaler, §2, pp. 4–5. Separate the following steps:

- Account for the factor $X^{m_0}$ even when $c_0=0$. Treat a single monomial and reduce the normalized two-term case to the linear expression by comparing the circle means under $z\mapsto z^r$ for an integer $r\ge1$, including zeros on the circle.
- With $m_0=0$ and $N\ge2$, use the listed upper index $L=m_N$ rather than the degree. For the reversal $Q(X)=\sum_{j=0}^N c_jX^{L-m_j}$, relate evaluation at the inverse to reflection of the circle parameter. Account for the factor of modulus one, without conjugating coefficients.
- Apply the derivative estimate separately to $P$ and $Q$, accounting for their actual degrees and the constant cases. Do not apply induction for nonzero polynomials to a vanishing derivative.
- Track the weights $m_j$ and $L-m_j$ in the original and reversed lists. Identify the respective derivative positions $j-1$ for $j>0$ and $N-1-j$ for $j<N$. Handle the missing endpoints with zero weight and the out-of-range binomial convention in (2.6)–(2.7). Combine the two estimates by symmetry and Pascal’s rule as in (2.8).

## Sources

- S. Akhtari and J. D. Vaaler, [*Lower bounds for Mahler measure that depend on the number of monomials*](https://arxiv.org/pdf/1810.12413v1), arXiv:1810.12413v1, (1.2)–(1.3), p. 1, the historical comparison preceding Theorem 1.1 and (1.4)–(1.6), p. 2, and §2, pp. 4–5.
- Journal edition: [*International Journal of Number Theory* **15** (2019), no. 7, 1425–1436](https://doi.org/10.1142/S1793042119500805) (not read; unverified).
- Mathlib: [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Polynomial/MahlerMeasure.lean#L226 "Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots") for the root product and [Polynomial.norm_coeff_le_choose_mul_mahlerMeasure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Polynomial/MahlerMeasure.lean#L364 "Polynomial.norm_coeff_le_choose_mul_mahlerMeasure") for the degree bound only.
- H. Queffélec and R. Zarouf, [*On Bernstein’s inequality for polynomials*](https://arxiv.org/pdf/1903.10801v1), arXiv:1903.10801v1, (1.1), p. 3, and Theorem 5.1, (5.1), p. 22, for a polynomial of positive degree. The [version record](https://arxiv.org/abs/1903.10801) lists *Analysis and Mathematical Physics* (2019).
