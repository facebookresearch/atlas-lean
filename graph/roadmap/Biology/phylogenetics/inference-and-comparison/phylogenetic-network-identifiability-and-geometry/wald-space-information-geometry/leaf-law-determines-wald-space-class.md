# The leaf law determines the wald-space class

Fix $N \ge 2$ and a forest $F \in \widetilde{\mathcal W}_N$ as in [wald space](wald-space.md). Extend the [two-state symmetric process](two-state-leaf-covariance-and-conditional-variance.md) to $F$ as follows. Root each component at any vertex and assign the roots independent fair bits, including at isolated labelled vertices. Along each edge $e$ directed away from its root, copy the parent's bit with probability $1-\lambda_e/2$ and flip it with probability $\lambda_e/2$, where $\lambda_e$ is the edge weight. The flip decisions are independent of each other and of the root bits.

At weight zero the two endpoint states agree. At weight one the child has law $\mathrm{Bern}(1/2)$ for either parent state, and the processes on the two sides of the edge are independent.

Write $p_F(s)$ for the probability that the leaf states in label order equal $s \in \{0,1\}^N$. For any $F_1,F_2 \in \widetilde{\mathcal W}_N$, equality of their wald-space classes is equivalent to equality of their leaf laws (Lemma 2.2):

$$F_1 \sim F_2 \quad\Longleftrightarrow\quad p_{F_1}(s) = p_{F_2}(s) \text{ for every } s \in \{0,1\}^N.$$

## Depends on

- [Wald space](wald-space.md)
- [Leaf covariance and conditional variance for the two-state symmetric process](two-state-leaf-covariance-and-conditional-variance.md)

## Proof depends on

- [Buneman split index and split weights of a tree metric](../../../distance-methods/neighbor-joining/buneman-split-index-and-split-weights-of-a-tree.md)
- [Pairwise compatible splits determine a unique unrooted X-tree](../../../distance-methods/neighbor-joining/pairwise-compatible-splits-determine-a-unique-un.md)
- [Reconstructing a tree metric from Buneman indices](../../../distance-methods/neighbor-joining/tree-metric-reconstruction/buneman-reconstruction.md)
- [Linear independence of the edge split metrics](../../../distance-methods/neighbor-joining/tree-metric-reconstruction/independent-edge-splits.md)

## Sources

- M. K. Garba et al., *Information geometry for phylogenetic trees*, J. Math. Biol. 82 (2021), 19. [PMC7884381](https://pmc.ncbi.nlm.nih.gov/articles/PMC7884381/), Sections 2.3–2.4, Equation (2.1), Lemma 2.2, Appendix A (Equation (6.2)) and Appendix B.
