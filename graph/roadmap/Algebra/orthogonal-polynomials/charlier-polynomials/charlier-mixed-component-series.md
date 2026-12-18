# Weighted series of type 3 Charlier overlays

Fix an integer $k\ge2$. Let $a_i,r_i$ for $1\le i\le k$ and $x_{ij}$ for $1\le i<j\le k$ be independent indeterminates, with $x_{ji}=x_{ij}$ for $i<j$. For each integer $N\ge0$, use the set $H_N$ of superimposed Charlier configurations and its weight $w$ for these parameters. In a configuration $h\in H_N$, write $A_i$ for the domain of its $i$-th permutation $\sigma_i$. Let $H_N^{(3)}$ consist of the configurations in which every label lies in at least one $A_i$ and every cycle of every $\sigma_i$ contains a label in some $A_j$ with $j\ne i$. Let $M=(n_{ij})$ range over symmetric $k\times k$ matrices of nonnegative integers with zero diagonal, and set $n_i=\sum_{j=1}^k n_{ij}$, $|M|=\sum_{1\le i<j\le k}n_{ij}$, and $S_i=\sum_{1\le j\le k,\ j\ne i}r_jx_{ij}$. For each integer $m\ge0$, the rising factorial is $(u)_m=\prod_{h=0}^{m-1}(u+h)$, with $(u)_0=1$. In $R[[z]]$, where $R=\mathbb{Q}[a_1,\ldots,a_k,r_1,\ldots,r_k,(x_{ij})_{1\le i<j\le k}]$ and $z$ is the formal series variable, one has

$$
\sum_{N\ge0}\frac{z^N}{N!}\sum_{h\in H_N^{(3)}}w(h)
=\sum_M z^{|M|}\left(\prod_{i=1}^k\frac{(a_i)_{n_i}}{(1-zS_i)^{n_i}}\right)\prod_{1\le i<j\le k}\frac{x_{ij}^{n_{ij}}}{n_{ij}!}.
$$

Each reciprocal power is the inverse of the indicated nonnegative integer power in $R[[z]]$.

## Depends on

- [Superimposed Charlier configurations](superimposed-charlier-configurations.md)
- [Exponential generating function of a marked class](../../../Combinatorics/elementary-enumeration/analytic-combinatorics/symbolic-methods-and-marked-parameters/marked-generating-functions/exponential-marked-series.md)

## Proof depends on

- [Rising factorial generates Stirling numbers of the first kind](../../../Combinatorics/stirling-bell-eulerian/stirling-lah-numbers/stirling-numbers-of-the-first-kind/sum-stirling-first-mul-x-pow.md)
- [Marked generating function of a labelled product](../../../Combinatorics/elementary-enumeration/analytic-combinatorics/symbolic-methods-and-marked-parameters/labelled-marked-generating-functions/marked-labelled-product-egf.md)

## Sources

- Ira M. Gessel and Pallavi Jayawant, "Multilinear generating functions for Charlier polynomials", Journal of Statistical Planning and Inference 140 (2010), 2230–2236, doi:10.1016/j.jspi.2010.01.019; arXiv:0906.1553v1, §3.2, pp. 5–7, enumeration of type 3 digraphs by reduction and edge expansion.
