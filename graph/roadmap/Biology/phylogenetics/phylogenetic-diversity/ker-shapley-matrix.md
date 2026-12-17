# The null space of the Shapley transformation matrix

Let $T$ be an unrooted binary
phylogenetic tree on a finite set $X$ of $n \ge 3$ taxa: a finite tree whose leaves, the vertices
of degree $1$, are labelled bijectively by $X$, and whose other vertices have degree $3$. Removing
an edge $k$ splits the taxa into two sides: those whose leaves are closer to one endpoint of $k$
than to the other, and the rest. Let $c(i, k)$ be the number of taxa on the side of $k$ that
contains the taxon $i$, let $f(i, k) = n - c(i, k)$, and let $M$ be the matrix with rows indexed
by the taxa, columns by the edges, and entries $M[i, k] = f(i, k) / (n\, c(i, k))$. For each
taxon $i$ let $e_i$ be the edge at the leaf of $i$, and call the other edges internal. Then the
edges $e_i$ are distinct, there are $n - 3$ internal edges, and the null space of $M$, the space
of real vectors $w$ indexed by the edges with $\sum_k M[i, k]\, w_k = 0$ for every taxon $i$, has
dimension $n - 3$. A basis of it is formed by the vectors $w_I$, one for each internal edge $I$,
with

$$(w_I)_{e_i} = -\frac{f(i, I) - 1}{(n - 2)\, c(i, I)}, \qquad (w_I)_I = 1,$$

for every taxon $i$, and $(w_I)_J = 0$ for every other internal edge $J$.

## Sources

- Wicke and Fischer (2019), Theorem 2 (p. 4 of arXiv:1707.09908v2), who credit it to Haake, Kashiwada and Su (2008), with the numbers of edges recalled on p. 3.
