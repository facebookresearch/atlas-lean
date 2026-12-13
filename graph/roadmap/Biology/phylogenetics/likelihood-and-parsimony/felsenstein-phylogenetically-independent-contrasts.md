# Felsenstein's phylogenetically independent contrasts theorem

This node covers J. Felsenstein's phylogenetically independent contrasts (PIC) theorem (1985) for comparative analysis of continuous traits across $n$ related species. Let $T$ be a known rooted binary tree with $n$ leaves and positive branch lengths, and suppose a continuous character $X$ evolves along the edges of $T$ by independent Brownian motion with rate $\sigma^2 > 0$, so the leaf vector $X = (X_1, \dots, X_n) \sim \mathcal{N}(\mu\mathbf{1}, \sigma^2 C_T)$ where $(C_T)_{ij}$ is the shared root-to-MRCA path length of leaves $i$ and $j$. Felsenstein's postorder recursion forms, at each of the $n - 1$ internal nodes $k$ with children $i, j$ at effective branch lengths $v_i', v_j'$, the standardized contrast

$$
u_k = \frac{\hat{X}_i - \hat{X}_j}{\sqrt{v_i' + v_j'}},
$$

and replaces the subtree by a single node with weighted-average value $\hat{X}_k = (v_j' \hat{X}_i + v_i' \hat{X}_j)/(v_i' + v_j')$ and lengthened parent branch $v_k' = v_k + v_i' v_j' / (v_i' + v_j')$. Felsenstein proved that $(u_1, \dots, u_{n-1})$ are mutually independent $\mathcal{N}(0, \sigma^2)$ random variables, providing an exact $O(n)$ orthogonal diagonalization of $C_T$ and an unbiased sufficient estimator $\hat{\sigma}^2 = \frac{1}{n-1}\sum_{k=1}^{n-1} u_k^2$ of the evolutionary rate.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Brownian motion model on a rooted binary metric tree $T$ and covariance matrix $C_T$ of leaf values.
2. Postorder definition of Felsenstein's contrasts $u_k$, weighted averages $\hat{X}_k$, and effective branch lengths $v_k'$.
3. Inductive proof that $(u_1, \dots, u_{n-1})$ are zero-mean, mutually independent Gaussian variables with identical variance $\sigma^2$, and equivalence to generalized least squares (GLS) on $C_T$.

## Sources

- J. Felsenstein, "Phylogenies and the comparative method", *The American Naturalist* 125 (1985), 1–15.
- T. Garland and A. R. Ives, "Using the past to predict the present: confidence intervals for regression equations in phylogenetic comparative methods", *The American Naturalist* 155 (2000), 346–364.
