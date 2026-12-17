# Principal minors of a directed Laplacian

Let $K$ be a field and let $G$ be a directed graph on $\{1,\ldots,n\}$ with $n\ge 1$, no loops, and at most one edge per ordered pair. Give each edge a label in $K\setminus\{0\}$. For $i\ne j$, put $M_{ij}$ equal to the label of $j\to i$, or zero if that edge is absent, and put $M_{jj}=-\sum_{i\ne j}M_{ij}$. For a root $r\in\{1,\ldots,n\}$, let $W_r$ be the sum of the products of edge labels over all spanning trees directed toward $r$: the root has no outgoing edge, and every other vertex has exactly one outgoing edge and reaches $r$ by following the selected edges. Use zero for an empty sum and one for an empty product. If $M^{(r)}$ is obtained from $M$ by deleting row and column $r$, then

$$
\det M^{(r)}=(-1)^{n-1}W_r.
$$

For $n=1$, the determinant on the left is the empty determinant, equal to one.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Thomson and J. Gunawardena, The rational parameterisation theorem for multisite post-translational modification systems, J. Theor. Biol. 261 (2009), 626–636, doi:10.1016/j.jtbi.2009.09.003, §2.2 (Laplacian convention), §2.3, Theorem 1 (principal-minor case of Tutte’s formula).
