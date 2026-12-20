# Alternating evaluations extract a factorial-scaled coefficient

Let $n\ge 2$ and $r\ge 0$ be integers, set $R=\mathbb Z/n\mathbb Z$, and write $\overline z$ for the class of an integer $z$ in $R$. Let $a_0,\ldots,a_r\in R$ and set $P(X)=\sum_{k=0}^r a_kX^k$ in $R[X]$; the coefficient $a_r$ is allowed to be zero. Then

$$\sum_{i=0}^r \overline{(-1)^{r-i}\binom{r}{i}}\,P(\overline i)=\overline{r!}\,a_r.$$

Here $\binom{r}{i}$ is the binomial coefficient. The sum is indexed by integers $i$, so it includes every index even if some evaluation points coincide in $R$. For $r=0$ it reduces to $P(\overline 0)=a_0$.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Explicit formula for Stirling numbers of the second kind](../../../../Combinatorics/stirling-bell-eulerian/stirling-lah-numbers/stirling-numbers-of-the-second-kind/stirling-second-mul-factorial-eq-sum.md)

## Proof

For each integer $k$ with $0\le k\le r$, the alternating integer sum $\sum_{i=0}^r(-1)^{r-i}\binom{r}{i}i^k$ is zero if $k<r$ and equals $r!$ if $k=r$. This is the Stirling-number identity in the indicated range, with $0^0=1$ for the constant monomial. Expand $P$ in the sum and interchange the two finite sums. Reducing the integer identities in $R$ removes all terms with $k<r$ and leaves $\overline{r!}\,a_r$.

## Sources

- E. Specker, N. Hungerbühler, and M. Wasem, [*The ring of polyfunctions over ℤ/nℤ*](https://arxiv.org/pdf/2106.11788v2), *Communications in Algebra* 51 (2023), 116–134. In arXiv:2106.11788v2, §2.1, equation (3) and the subsequent coefficient calculation in the proof of Theorem 2, p. 5, give the monomial identity and its application to polynomial evaluations.
