# Absolute box increment as a mixed-derivative integral

Let $k\ge1$ be an integer and let $g:[0,1]^k\to\mathbb R$ be continuous. For each nonempty subset of $\{1,\ldots,k\}$, assume that differentiating $g$ once in each coordinate of the subset, in increasing order, gives a continuous derivative on the cube. Use one-sided derivatives at coordinate endpoints, and denote the derivative using all $k$ coordinates by $Dg$. Let $R=\prod_{j=1}^k[a_j,b_j]$ with $0\le a_j<b_j\le1$ for every $j$. For each $e\subseteq\{1,\ldots,k\}$ let $v_e$ be the vertex of $R$ with coordinate $b_j$ when $j\in e$ and $a_j$ otherwise. Then

$$\left|\sum_{e\subseteq\{1,\ldots,k\}}(-1)^{k-|e|}g(v_e)\right|=\left|\int_R Dg(z)\,dz\right|,$$

where $dz$ denotes product Lebesgue measure.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Dick, F. Y. Kuo and I. H. Sloan, "High-dimensional integration: the quasi-Monte Carlo way", Acta Numerica 22 (2013), 133–288, doi:10.1017/S0962492913000044, p. 259, displayed box-increment equality following Definition 6.23.
