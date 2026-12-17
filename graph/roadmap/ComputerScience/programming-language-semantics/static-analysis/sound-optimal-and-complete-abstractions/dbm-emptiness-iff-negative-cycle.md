# A difference-bound matrix is infeasible exactly when its graph has a negative cycle

Let $K$ be $\mathbb{Q}$ or $\mathbb{R}$, let $n$ be a nonnegative integer, and let $m$ be an $n\times n$ difference-bound matrix with entries in $K\cup\{+\infty\}$. Its potential graph has vertices $0,\ldots,n-1$ and an edge $i\to j$ of weight $m_{ij}$ exactly when $m_{ij}\in K$, including when $i=j$. There is no assignment $s\in K^n$ satisfying $s_j-s_i\le m_{ij}$ for every finite entry if and only if the potential graph contains a strictly negative cycle. Here a cycle is a sequence $i_0,\ldots,i_\ell$ of vertices with $\ell\ge 1$, $i_\ell=i_0$, and an edge $i_r\to i_{r+1}$ for each $0\le r<\ell$; it is strictly negative when the sum of those edge weights, counted with multiplicity, is less than zero.

## Depends on

- [Difference-bound matrices and octagons](difference-bound-matrices-and-octagons.md)
- [Rational DBMPath Weight](rational-dbmpath-weight.md)
- [Real DBMPath Weight](real-dbmpath-weight.md)

## Proof depends on

- [A path weight bounds the difference between its endpoints](dbm-path-implies-difference-bound.md)

## Sources

- Antoine Miné, "The Octagon Abstract Domain", Proceedings of the Eighth Working Conference on Reverse Engineering (WCRE 2001), IEEE, 2001, pp. 310–319, doi:10.1109/WCRE.2001.957836; author version arXiv:cs/0703084v2, Section V.A, Theorem 2(1), p. 4.
