# Closedness and operator norm of a countable orthogonal sum

Let $A_j:D_j\subseteq H_j\to H_j$ be linear operators on separable complex Hilbert spaces, indexed by $j\ge1$. In the Hilbert sum $H=\bigoplus_j H_j$, take the block operator $Ax=(A_jx_j)_j$ on its maximal block domain

$$D(A)=\{x\in H:x_j\in D_j\text{ for every }j,\quad \sum_j\|A_jx_j\|^2<\infty\}.$$

Then $A$ is closed if and only if every $A_j$ is closed. Also $\|A\|=\sup_j\|A_j\|$, where for a possibly unbounded map $T$ the norm denotes $\sup\{\|Tx\|:x\in D(T),\ \|x\|\le1\}$ in $[0,\infty]$. In particular, boundedness on the block domain requires one bound valid for all blocks, not just a finite norm for each individual block.

## Depends on

- [Domain of a countable orthogonal sum of operators](../../../spectral-theory/partial-hilbert-operators/graph-closure-under-orthogonal-decomposition/domain-of-a-countable-orthogonal-sum-of-operators.md)
- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md): the squared norm of a family in $H$ is the sum of its squared component norms.
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): each summand has a countable dense subset, as in Teschl’s standing convention (p. 48).

## Proof depends on

- [Closedness of a partial linear map](../../../spectral-theory/partial-hilbert-operators/closed-partial-linear-map.md): closedness concerns the graph in the product norm. Suppose $x^{(n)}\to x$ and $Ax^{(n)}\to y$. The same convergence holds in each coordinate because coordinate projection has norm at most one. If all block graphs are closed, $x_j\in D_j$ and $A_jx_j=y_j$ for every $j$. Now $y\in H$ supplies exactly the missing square-summability of the images, so $x\in D(A)$ and $Ax=y$. This proves graph closedness since in a metric space each point in the closure can be approached by a sequence (choose errors below $1/n$). Conversely, embed any convergent sequence of pairs in a single block graph as pairs supported in that coordinate. If the full graph is closed, its limit belongs to the full graph; taking the coordinate shows the limit belongs to the block graph.
- [Bounded linear operator between normed spaces, and its operator norm](../../operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): let $M=\sup_j\|A_j\|$. If $M<\infty$, then $\|Ax\|^2=\sum_j\|A_jx_j\|^2\le M^2\sum_j\|x_j\|^2=M^2\|x\|^2$ for every $x\in D(A)$. In the other direction each $u\in D_j$ of norm at most one gives a one-coordinate input in $D(A)$ of the same norm, whose image has norm $\|A_ju\|$. Taking the two suprema yields $\|A\|\ge M$, including the case $M=\infty$.

## Related topics

- [Operator norm of a direct sum is the maximum of the norms](norm-prod-map.md): the two-block bounded-map statement for maximum-norm products.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=103), AMS Graduate Studies in Mathematics 157 (2014), §2.5, (2.98), printed p. 89. The closedness equivalence is posed as an exercise in Problem 2.26 and the norm identity in Problem 2.27, printed p. 91. Both proofs use the square-summable block-image domain from (2.98).
