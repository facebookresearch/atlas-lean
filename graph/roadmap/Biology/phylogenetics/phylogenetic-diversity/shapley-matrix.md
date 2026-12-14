# The Shapley transformation matrix of an unrooted binary phylogenetic tree

Let $T$ be an
unrooted binary phylogenetic tree on a finite set $X$ of $n$ taxa: a finite tree whose leaves, the
vertices of degree $1$, are labelled bijectively by $X$, and whose other vertices have degree $3$.
Removing an edge $k$ splits the taxa into two sides: those whose leaves are closer to one endpoint
of $k$ than to the other, and the rest. The split count $c(i, k)$ is the number of taxa on the
side of $k$ that contains the taxon $i$, and $f(i, k) = n - c(i, k)$. The Shapley transformation
matrix of $T$ has its rows indexed by the taxa, its columns by the edges of $T$, and the entries

$$M[i, k] = \frac{f(i, k)}{n\, c(i, k)}.$$

## Sources

- introduced here, for the Shapley transformation matrix of Wicke and Fischer (2019), Definition 1 (p. 3 of arXiv:1707.09908v2), which is defined there as the matrix that maps the vector of edge lengths to the Shapley value; these are its entries by their Theorem 1 (p. 4), with the split counts of their Definition 2 (p. 4).
