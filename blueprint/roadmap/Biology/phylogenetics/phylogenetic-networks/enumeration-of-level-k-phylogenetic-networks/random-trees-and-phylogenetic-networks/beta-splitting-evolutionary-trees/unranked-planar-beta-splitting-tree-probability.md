# Unranked planar Beta-splitting tree probability

This page concerns the Beta-splitting evolutionary model without extinction, at a coarser resolution than ranked trees. It asks how likely the model is to produce a given planar binary tree when the order of the splits is not recorded.

Fix $\alpha, \beta > -1$. Let $B_1, B_2, \dots$ be i.i.d. $\mathrm{Beta}(\alpha + 1, \beta + 1)$ and $U_1, U_2, \dots$ i.i.d. uniform on $[0,1]$, independent of the $B_i$. Start with a single root labelled by the interval $[0,1]$, which records the diversification potential of the lineage. At step $i$, find the leaf whose interval $[a,b]$ contains $U_i$. Make it internal node $i$ and split it into a left leaf $[a, a + (b-a)B_i]$ and a right leaf $[a + (b-a)B_i, b]$. After $n-1$ steps this gives a random ranked planar binary tree with $n$ leaves, whose left and right children are distinguished and whose internal nodes are labelled $1, \dots, n-1$ in the order of the splits.

A planar binary tree distinguishes the left and right child of each internal node but does not label its internal nodes, so the order of the splits is forgotten. For a planar binary tree $\mathbf{t}$ with $n$ leaves, $\mathcal{I}(\mathbf{t})$ is the set of its $n-1$ internal nodes. For $i \in \mathcal{I}(\mathbf{t})$, $n_i^L$ and $n_i^R$ are the numbers of internal nodes in the left and right subtrees of $i$. $\mathbb{P}(\mathbf{t})$ is the probability that the construction gives a ranked planar tree whose ranking, once forgotten, gives $\mathbf{t}$. $B(x, y) = \int_0^1 b^{x-1}(1-b)^{y-1}\, db$ is the Beta function.

**Lemma.** Forgetting the ranking, an (unranked) planar binary tree $\mathbf{t}$ with internal node set $\mathcal{I}(\mathbf{t})$ has probability

$$
\mathbb{P}(\mathbf{t}) = (n-1)! \prod_{i \in \mathcal{I}(\mathbf{t})} \frac{B(n_i^L + \alpha + 1,\ n_i^R + \beta + 1)}{(n_i^L + n_i^R + 1)\, B(\alpha + 1, \beta + 1)}.
$$

## Expansion

Each ranked planar tree has probability $\prod_i B(n_i^L + \alpha + 1,\ n_i^R + \beta + 1)/B(\alpha + 1, \beta + 1)$, and this product does not depend on the ranking. So summing over the rankings compatible with a planar shape multiplies it by the number of such rankings, $\prod_i \binom{n_i^L + n_i^R}{n_i^L}$, which rewrites as the factor $(n-1)!/\prod_i (n_i^L + n_i^R + 1)$.

## Sources

- Raazesh Sainudiin, Amandine Véber, "A Beta-splitting model for evolutionary trees", Royal Society Open Science 3 (2016), 160016, <https://doi.org/10.1098/rsos.160016>. Published version of arXiv:1511.08828, cited next; locators there refer to the arXiv version.
- Raazesh Sainudiin, Amandine Veber, "A Beta-splitting model for evolutionary trees", arXiv (2015). Lemma 1 (Section 4.1). <https://doi.org/10.48550/arXiv.1511.08828>
