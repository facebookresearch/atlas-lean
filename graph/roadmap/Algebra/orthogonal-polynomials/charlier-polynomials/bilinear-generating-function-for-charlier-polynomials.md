# Bilinear generating function for renormalized Charlier polynomials

Let $a,b,r,s$ be indeterminates and $x$ the formal series variable. Write $(u)_0=1$ and $(u)_k=u(u+1)\cdots(u+k-1)$ for the rising factorial. For each integer $n\ge 0$, use the renormalized Charlier polynomial

$$
C_n(a,r)=\sum_{k=0}^{n}\binom{n}{k}(a)_k\,r^{n-k}.
$$

The bilinear identity in $\mathbb Q[a,b,r,s][[x]]$ is

$$
\sum_{n\ge0}C_n(a,r)C_n(b,s)\frac{x^n}{n!}
=\exp(rsx)\sum_{n\ge0}\frac{(a)_n(b)_n}{(1-sx)^{n+a}(1-rx)^{n+b}}\frac{x^n}{n!}.
$$

The parameters are crossed: the factor containing $s$ has exponent $n+a$, and the factor containing $r$ has exponent $n+b$. The reciprocal powers are formal binomial series, with $(1-z)^{-u}=\sum_{j\ge0}(u)_j z^j/j!$. Thus only indices $n\le N$ on the right contribute to the coefficient of $x^N$.

## Depends on

- [Exponential generating function of a marked class](../../../Combinatorics/elementary-enumeration/analytic-combinatorics/symbolic-methods-and-marked-parameters/marked-generating-functions/exponential-marked-series.md), for the $x^n/n!$ convention with polynomial weights.
- [Exponential of a power series with zero constant coefficient](../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/exp-of-constant-coeff-zero.md), here applied to $rsx$.
- [Multiplicativity of formal binomial powers](../../../RingTheory/formal-power-series/binomial-series-subst-mul.md), for the binomial-series convention at constant term one.

## Proof depends on

- [Rising factorial generates Stirling numbers of the first kind](../../../Combinatorics/stirling-bell-eulerian/stirling-lah-numbers/stirling-numbers-of-the-first-kind/sum-stirling-first-mul-x-pow.md), for the permutation weight in Gessel–Jayawant, §2.1, Fact 1 (arXiv v1, p. 3). Each cycle receives weight $a$ and each point outside the permutation receives weight $r$.
- [Marked generating function of a labelled product](../../../Combinatorics/elementary-enumeration/analytic-combinatorics/symbolic-methods-and-marked-parameters/labelled-marked-generating-functions/marked-labelled-product-egf.md) and [Marked generating function of a labelled set](../../../Combinatorics/elementary-enumeration/analytic-combinatorics/symbolic-methods-and-marked-parameters/labelled-marked-generating-functions/marked-labelled-set-egf.md), for the component decomposition in the proof of the multilinear formula (v1, §3, pp. 3–7).
- Gessel–Jayawant, equation (1) (v1, p. 2), specialized in §4 (p. 7) to two families: the only independent matrix entry is $n_{12}$, and both row sums are $n_{12}$.

## Expansion

Specialize the multilinear identity to $k=2$ and $x_{12}=x$, retaining the polynomial normalization and reading the equality coefficient by coefficient.

## Related results

- [Unsigned Charlier polynomials of order 0](unsigned-charlier-order0.md), the specialization $C_n(a,1)$ of the normalization above.

## Sources

- The bilinear formula as stated in Ira M. Gessel and Pallavi Jayawant, [*Multilinear generating functions for Charlier polynomials*](https://doi.org/10.1016/j.jspi.2010.01.019), *Journal of Statistical Planning and Inference* **140** (2010), no. 8, 2230–2236. Locators refer to [arXiv:0906.1553v1](https://arxiv.org/pdf/0906.1553v1): p. 1 for the renormalization; equation (1), p. 2; and §4, equation (3), p. 7, for the bilinear specialization.
