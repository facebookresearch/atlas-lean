# Multilinear generating function for renormalized Charlier polynomials

Fix an integer $k\ge2$. Let $a_i,r_i$ for $1\le i\le k$ be independent coefficient indeterminates and $x_{ij}$ for $1\le i<j\le k$ be independent formal series variables, with $x_{ji}=x_{ij}$ for $i<j$. Both sums below run over symmetric $k\times k$ matrices $M=(n_{ij})$ with nonnegative integer entries and zero diagonal. Put $n_i=\sum_{j=1}^k n_{ij}$ and $S_i=\sum_{1\le j\le k,\ j\ne i}r_jx_{ij}$. For integers $m\ge0$, write $(u)_m=\prod_{h=0}^{m-1}(u+h)$ for the rising factorial, with $(u)_0=1$. For each integer $n\ge0$, use the normalization $C_n(a,r)=\sum_{m=0}^n\binom{n}{m}(a)_m r^{n-m}$. The following equality holds in the formal series ring in the $x_{ij}$ over $\mathbb{Q}[a_1,\ldots,a_k,r_1,\ldots,r_k]$:

$$
\sum_M \left(\prod_{i=1}^k C_{n_i}(a_i,r_i)\right)\prod_{1\le i<j\le k}\frac{x_{ij}^{n_{ij}}}{n_{ij}!}
=\left(\prod_{1\le i<j\le k}\exp(r_ir_jx_{ij})\right)\sum_M \left(\prod_{i=1}^k (a_i)_{n_i}(1-S_i)^{-(n_i+a_i)}\right)\prod_{1\le i<j\le k}\frac{x_{ij}^{n_{ij}}}{n_{ij}!}.
$$

Here $(1-S_i)^{-u}=\sum_{m\ge0}(u)_m S_i^m/m!$. For an integer $D\ge0$, only matrices with $\sum_{1\le i<j\le k}n_{ij}\le D$ can contribute to a coefficient of total degree $D$.

## Depends on

- [Exponential generating function of a marked class](../../../Combinatorics/elementary-enumeration/analytic-combinatorics/symbolic-methods-and-marked-parameters/marked-generating-functions/exponential-marked-series.md)
- [Exponential of a power series with zero constant coefficient](../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/exp-of-constant-coeff-zero.md)
- [Multiplicativity of formal binomial powers](../../../RingTheory/formal-power-series/binomial-series-subst-mul.md)

## Proof depends on

- [Superimposed Charlier configurations](superimposed-charlier-configurations.md)
- [Weighted series of superimposed Charlier configurations](charlier-overlay-weight-series.md)
- [Weighted series of type 3 Charlier overlays](charlier-mixed-component-series.md)
- [Rising factorial generates Stirling numbers of the first kind](../../../Combinatorics/stirling-bell-eulerian/stirling-lah-numbers/stirling-numbers-of-the-first-kind/sum-stirling-first-mul-x-pow.md)
- [Marked generating function of a labelled product](../../../Combinatorics/elementary-enumeration/analytic-combinatorics/symbolic-methods-and-marked-parameters/labelled-marked-generating-functions/marked-labelled-product-egf.md)
- [Marked generating function of a labelled set](../../../Combinatorics/elementary-enumeration/analytic-combinatorics/symbolic-methods-and-marked-parameters/labelled-marked-generating-functions/marked-labelled-set-egf.md)

## Sources

- Ira M. Gessel and Pallavi Jayawant, "Multilinear generating functions for Charlier polynomials", Journal of Statistical Planning and Inference 140 (2010), 2230–2236, doi:10.1016/j.jspi.2010.01.019; arXiv:0906.1553v1, §1, p. 1, equation (1), p. 2, and §3, equation (2) and its proof, pp. 3–7.
