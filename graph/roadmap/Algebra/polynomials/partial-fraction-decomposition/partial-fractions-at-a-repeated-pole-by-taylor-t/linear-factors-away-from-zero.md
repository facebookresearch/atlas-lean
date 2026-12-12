# Computing the local numerator from the other linear factors

Let $K$ be algebraically closed. Choose pairwise distinct nonzero $a_1,\ldots,a_k\in K$, positive integers $m_0,m_1,\ldots,m_k$, and a polynomial $N\in K[t]$. Set

$$D=t^{m_0}\prod_{i=1}^k(t-a_i)^{m_i}.$$

For each $i$ define a polynomial of degree less than $m_0$ by

$$s_i(t)=(-1)^{m_i}\sum_{j=0}^{m_0-1}\binom{m_i-1+j}{j}\frac{t^j}{a_i^{m_i+j}}.$$

With $[\;]_{<m_0}$ denoting truncation just before degree $m_0$, the numerator over $t^{m_0}$ is

$$t^{m_0}\operatorname{Frac}(N/D,t^{m_0})=\bigl[N(t)\,s_1(t)\cdots s_k(t)\bigr]_{<m_0}.$$

Each $s_i$ represents the first $m_0$ coefficients of $1/(t-a_i)^{m_i}$. Truncating the individual factors does not remove the need to truncate their product with $N$.

## Depends on

- [The numerator at zero from a truncated power series](truncating-the-regular-factor.md)
- [Generating function of shifted binomial coefficients](../../../../NumberTheory/linear-recurrences/second-order-sequences/hyper-leonardo-numbers/choose-add-power-series-mul-one-sub-pow.md), for the binomial coefficients in an inverse power.

## Proof depends on

- [The numerator at zero from a truncated power series](truncating-the-regular-factor.md)
- [Generating function of shifted binomial coefficients](../../../../NumberTheory/linear-recurrences/second-order-sequences/hyper-leonardo-numbers/choose-add-power-series-mul-one-sub-pow.md), with exponent $m_i$ and variable $t/a_i$, after mapping the integer coefficients to $K$.
- [Semirings and formal power series on a free monoid](../../../../TheoryOfComputation/regular-languages/automata-and-expressions/weighted-automata-and-rational-series/semirings-and-formal-power-series.md), for multiplying the one-variable series before truncating.

## Expansion

Formalize the expansion of each nonzero linear factor on p. 82 and the final truncation in Xin, Corollary 2-4.15 (p. 83). Keep the sign indexed by $m_i$ and the exponent of $a_i$ indexed by $m_i+j$.

## Related results

- [Uniqueness of the polynomial decomposition for coprime powers](https://github.com/facebookresearch/atlas-lean/blob/3add838d4497a5f4cf157e4dbb5f1496dfafbe25/graph/roadmap/Algebra/polynomials/partial-fraction-decomposition/unique-cleared-coprime-powers.md)

## Sources

- Guoce Xin, [*The Ring of Malcev-Neumann Series and the Residue Theorem*](https://arxiv.org/pdf/math/0405133v1), Ph.D. dissertation, Brandeis University, May 2004, §2-4, the series expansion on p. 82 and Corollary 2-4.15, p. 83.
