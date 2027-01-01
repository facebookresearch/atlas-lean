# Recursive sparsest cut approximates Dasgupta's hierarchical clustering cost

Splitting a similarity graph recursively by approximate sparsest cuts yields a hierarchy whose Dasgupta cost is within $O(\alpha)$ of optimal, given an $\alpha$-approximate sparsest cut subroutine.

**Theorem (Dasgupta; Charikar–Chatziafratis).** Let $G=(V,E,w)$ be a graph with nonnegative edge weights and $|V|=n\ge1$. For a rooted binary tree $T$ with leaves $V$ define Dasgupta's cost

$$
\operatorname{cost}_G(T)=\sum_{\{i,j\}\in E}w_{ij}\,\big|\operatorname{leaves}(T[i\vee j])\big|,
$$

where $T[i\vee j]$ is the subtree rooted at the least common ancestor of $i$ and $j$. Let $\mathcal A$ be an $\alpha$-approximation algorithm for uniform sparsest cut. Then the tree obtained by recursively splitting each vertex set with $\mathcal A$ has cost at most $O(\alpha\log n)$ times the optimum (Dasgupta), and in fact at most $O(\alpha)$ times the optimum (Charikar–Chatziafratis). With the Arora–Rao–Vazirani algorithm this gives an $O(\sqrt{\log n})$-approximation. Moreover, assuming the small set expansion hypothesis, no polynomial-time algorithm approximates the optimal cost within any constant factor.

## Expansion

Define Dasgupta's cost and show it equals a sum over internal nodes of cut weights times subtree sizes. Lower bound the optimal cost by a sum over scales of the sparsest-cut values of the level sets, and compare each recursive split's contribution with the corresponding term, losing a factor $\alpha$ per split. The sharper $O(\alpha)$ analysis uses spreading-metric linear programming relaxations. The hardness reduces from small set expansion.

## Depends on

- [Dasgupta's cost](../../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/hierarchical-clustering-with-dasgupta-s-cost/cost.md)

## Proof depends on

- [Dasgupta's cost](../../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/hierarchical-clustering-with-dasgupta-s-cost/cost.md)

## Sources

- S. Dasgupta, *A cost function for similarity-based hierarchical clustering*, Proceedings of the 48th Annual ACM Symposium on Theory of Computing (2016), main approximation theorem. <https://doi.org/10.1145/2897518.2897527>
- M. Charikar and V. Chatziafratis, *Approximate hierarchical clustering via sparsest cut and spreading metrics*, Proceedings of the 28th Annual ACM-SIAM Symposium on Discrete Algorithms (2017), main theorems. <https://doi.org/10.1137/1.9781611974782.53>
