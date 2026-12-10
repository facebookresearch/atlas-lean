# Ranked planar Beta-splitting tree probability

This page concerns the Beta-splitting evolutionary model without extinction. It asks how likely the model is to produce a given unlabelled ranked planar binary tree with $n$ leaves, as a function of the shape of the tree and of the parameters $\alpha$ and $\beta$.

Fix $\alpha, \beta > -1$. Let $B_1, B_2, \dots$ be i.i.d. $\mathrm{Beta}(\alpha + 1, \beta + 1)$ and $U_1, U_2, \dots$ i.i.d. uniform on $[0,1]$, independent of the $B_i$. Start with a single root labelled by the interval $[0,1]$, which records the diversification potential of the lineage. At step $i$, find the leaf whose interval $[a,b]$ contains $U_i$. Make it internal node $i$ and split it into a left leaf $[a, a + (b-a)B_i]$ and a right leaf $[a + (b-a)B_i, b]$. So sister species share their parent's potential in Beta-distributed, possibly asymmetric, proportions, and a lineage is chosen to speciate next with probability equal to its potential. After $n-1$ steps this gives a random **ranked planar binary tree** with $n$ leaves.

A ranked planar binary tree distinguishes the left and right child of each internal node and labels the internal nodes $1, \dots, n-1$ in the order of the splits. It is unlabelled when the interval labels of its leaves are erased. Write $\mathbb{P}(\tau)$ for the probability that the construction, after its interval labels are erased, gives $\tau$. Write $B(x, y) = \int_0^1 b^{x-1}(1-b)^{y-1}\, db$ for the Beta function, so that $\mathrm{Beta}(\alpha+1, \beta+1)$ has density $b^{\alpha}(1-b)^{\beta}/B(\alpha+1, \beta+1)$ on $[0,1]$.

**Theorem.** For any unlabelled ranked planar binary tree $\tau$ with $n$ leaves, let $n_i^L$ and $n_i^R$ be the numbers of internal nodes in the left and right subtrees of internal node $i$. Then

$$
\mathbb{P}(\tau) = \prod_{i=1}^{n-1} \frac{1}{B(\alpha+1, \beta+1)} \int_0^1 b^{\,n_i^L + \alpha}(1 - b)^{\,n_i^R + \beta}\, db = \prod_{i=1}^{n-1} \frac{B(n_i^L + \alpha + 1,\ n_i^R + \beta + 1)}{B(\alpha + 1, \beta + 1)}.
$$

## Expansion

Condition on the split proportions $b_i$, which are the values of the $B_i$. The subsequent splits that fall into the left part of node $i$ are those with $U_j$ inside its left interval. Each such event has conditional probability proportional to $b_i$, so the $n_i^L$ left and $n_i^R$ right descendants of node $i$ contribute $b_i^{n_i^L}(1-b_i)^{n_i^R}$. Integrating each $b_i$ against the Beta density gives the product formula. The construction generalizes the Blum–François Beta-splitting model (the case $\alpha = \beta$) by letting the split of diversification potential between sister species be asymmetric. The Blum–François model is itself an approximate evolutionary construction of Aldous' Beta-splitting cladograms, and it coincides with them only at $\beta = 0$ (the Yule model).

## Sources

- Raazesh Sainudiin, Amandine Véber, "A Beta-splitting model for evolutionary trees", Royal Society Open Science 3 (2016), 160016, <https://doi.org/10.1098/rsos.160016>. Published version of arXiv:1511.08828, cited next; locators there refer to the arXiv version.
- Raazesh Sainudiin, Amandine Veber, "A Beta-splitting model for evolutionary trees", arXiv (2015). Theorem 1 (Section 3). <https://doi.org/10.48550/arXiv.1511.08828>
