# Isomorphic trees have permutation-equivalent Shapley transformation matrices

Let $T$ and
$T'$ be unrooted binary phylogenetic trees on a finite set $X$ of $n$ taxa: finite trees whose
leaves, the vertices of degree $1$, are labelled bijectively by $X$, and whose other vertices
have degree $3$. Removing an edge $k$ splits the taxa into two sides: those whose leaves are
closer to one endpoint of $k$ than to the other, and the rest. Let $c(i, k)$ be the number of
taxa on the side of $k$ that contains the taxon $i$, let $f(i, k) = n - c(i, k)$, and let $M$ and
$M'$ be the matrices of $T$ and $T'$ with rows indexed by the taxa, columns by the edges, and
entries $f(i, k) / (n\, c(i, k))$. Let $\varphi$ be a graph isomorphism from $T$ to $T'$, which
need not preserve the labels. Then there are a permutation $\sigma$ of $X$ and a bijection $\tau$
from the edges of $T$ to those of $T'$ such that $M'[\sigma(i), \tau(k)] = M[i, k]$ for every
taxon $i$ and edge $k$ of $T$, and a real vector $w$ indexed by the edges of $T$ lies in the null
space of $M$ if and only if $w \circ \tau^{-1}$ lies in the null space of $M'$.

## Sources

- Wicke and Fischer (2019), Theorem 3 (p. 5 of arXiv:1707.09908v2), who credit it to Haake, Kashiwada and Su (2008), with trees called isomorphic when a bijection between their edges maps one tree to the other, labels ignored (p. 5).
