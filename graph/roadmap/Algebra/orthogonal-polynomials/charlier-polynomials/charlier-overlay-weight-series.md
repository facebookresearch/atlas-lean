# Weighted series of superimposed Charlier configurations

Fix an integer $k\ge2$. Let $a_i,r_i$ for $1\le i\le k$ and $x_{ij}$ for $1\le i<j\le k$ be independent indeterminates, with $x_{ji}=x_{ij}$ for $i<j$. For each integer $N\ge0$, use the set $H_N$ of superimposed Charlier configurations and its weight $w$ for these parameters. For $m\ge0$, let $(u)_m=\prod_{h=0}^{m-1}(u+h)$ be the rising factorial, with $(u)_0=1$, and use the normalization $C_n(a,r)=\sum_{m=0}^n\binom{n}{m}(a)_m r^{n-m}$ for each integer $n\ge0$. In $R[[z]]$, where $R=\mathbb{Q}[a_1,\ldots,a_k,r_1,\ldots,r_k,(x_{ij})_{1\le i<j\le k}]$ and $z$ is the formal series variable, one has

$$
\sum_{N\ge0}\frac{z^N}{N!}\sum_{h\in H_N}w(h)
=\sum_M z^{|M|}\left(\prod_{i=1}^k C_{n_i}(a_i,r_i)\right)\prod_{1\le i<j\le k}\frac{x_{ij}^{n_{ij}}}{n_{ij}!}.
$$

The sum ranges over symmetric $k\times k$ matrices $M=(n_{ij})$ of nonnegative integers with zero diagonal, with $n_i=\sum_{j=1}^k n_{ij}$ and $|M|=\sum_{1\le i<j\le k}n_{ij}$.

## Depends on

- [Superimposed Charlier configurations](superimposed-charlier-configurations.md)
- [Exponential generating function of a marked class](../../../Combinatorics/elementary-enumeration/analytic-combinatorics/symbolic-methods-and-marked-parameters/marked-generating-functions/exponential-marked-series.md)

## Proof depends on

- [Rising factorial generates Stirling numbers of the first kind](../../../Combinatorics/stirling-bell-eulerian/stirling-lah-numbers/stirling-numbers-of-the-first-kind/sum-stirling-first-mul-x-pow.md)

## Sources

- Ira M. Gessel and Pallavi Jayawant, "Multilinear generating functions for Charlier polynomials", Journal of Statistical Planning and Inference 140 (2010), 2230–2236, doi:10.1016/j.jspi.2010.01.019; arXiv:0906.1553v1, §1, p. 1, §2.1, p. 3, and §3.1, p. 4.
