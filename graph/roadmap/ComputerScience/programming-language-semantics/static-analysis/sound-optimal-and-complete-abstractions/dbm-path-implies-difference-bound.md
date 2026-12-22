# A path weight bounds the difference between its endpoints

Let $K$ be $\mathbb{Q}$ or $\mathbb{R}$, let $n\ge 1$, and let $m$ be an $n\times n$ difference-bound matrix over $K\cup\{+\infty\}$. A finite entry $m_{ij}$ gives an edge $i\to j$ of that weight in the potential graph, with vertices indexed by $0\le i<n$; an infinite entry gives no edge. Let $s\in K^n$ satisfy $s_j-s_i\le m_{ij}$ for every finite entry. For any sequence $i_0,\ldots,i_\ell$ of vertices with $\ell\ge 1$ and an edge $i_r\to i_{r+1}$ for each $0\le r<\ell$, allowing repeated vertices, the endpoint difference is at most the sum of the edge weights:

$$
s_{i_\ell}-s_{i_0}\le \sum_{r=0}^{\ell-1}m_{i_r i_{r+1}}.
$$

## Depends on

- [Difference-bound matrices and octagons](difference-bound-matrices-and-octagons.md)
- [Rational DBMPath Weight](rational-dbmpath-weight.md)
- [Real DBMPath Weight](real-dbmpath-weight.md)

## Proof depends on

None.

## Sources

- Antoine Miné, "The Octagon Abstract Domain", Proceedings of the Eighth Working Conference on Reverse Engineering (WCRE 2001), IEEE, 2001, pp. 310–319, doi:10.1109/WCRE.2001.957836; author version arXiv:cs/0703084v2, Section V.B, p. 5, path-summation argument.
