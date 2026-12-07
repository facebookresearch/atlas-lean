# Even subsets determine phylogenetic diversity

This page concerns the phylogenetic diversity of subsets of taxa, the length of the smallest subtree of a phylogenetic tree (or, more generally, a sum of split weights) that connects them. It answers whether, and by which formula, the diversities of subsets of even cardinality fix those of subsets of odd cardinality.

Let $X$ be a finite set of taxa. A split $U|V$ is a bipartition of $X$ (the trivial split $\emptyset|X$ is allowed), and a split weight function $w$ assigns a non-negative weight $w_{U|V}$ to each split; a phylogenetic $X$-tree with branch lengths gives the split weight function whose value on the split induced by deleting an edge is that edge's length, and $0$ on all other splits. For $A \subseteq X$ let

$$
\mathcal{S}_A = \{B \subseteq X : B \cap A \neq \emptyset,\ A \setminus B \neq \emptyset\}.
$$

For a phylogenetic $X$-tree with branch lengths (or any split weight function $w$ on bipartitions $U|V$ of $X$), the **phylogenetic diversity** $\delta_A$ of $A$ is the total length of the smallest subtree connecting $A$, and with $\tilde w_B = w_{B|X\setminus B}/2$

$$
\delta_A = \sum_{B \in \mathcal{S}_A} \tilde w_B ;
$$

for a general split weight function this sum defines $\delta_A$. Let $\mathbb{T}_k$ be the tangent numbers, $\tanh x = \sum_{k \ge 0} \mathbb{T}_k x^k/k!$.

**Theorem.** Values on even subsets determine all values: for every $A \subseteq X$ of odd cardinality

$$
\delta_A = \sum_{\substack{B \subset A\\ |B| \text{ even}}} \frac{\mathbb{T}_{|A|-|B|}}{2^{|A|-|B|}}\, \delta_B .
$$

## Expansion

The formula $\delta_A = \sum_{B \in \mathcal{S}_A} \tilde w_B$ has the same shape as the corresponding formula for segregating-site probabilities, so the identity for segregation transfers to diversity by relabelling. For three taxa the odd-size formula reads $\delta_{abc} = (\delta_{ab} + \delta_{ac} + \delta_{bc})/2$, the familiar fact that the spanning tree of three leaves has half the length of the sum of the three pairwise distances. The tangent numbers arise from inclusion–exclusion over even and odd subsets.

## Sources

- David Bryant, Steffen Klaere, The link between segregation and phylogenetic diversity, arXiv:1008.4625 (2010). <https://doi.org/10.48550/arXiv.1008.4625>. Published version: Journal of Mathematical Biology 64(1-2) (2012), 149–162, <https://doi.org/10.1007/s00285-011-0409-5>; the arXiv version states this result as Theorem 3, part 2 (Section 3).
