# Weights of a linear combination of base models lie in the simplex

Let
$K, d \in \mathbb{N}$, let $W \in [0,1]^{K \times d}$ have columns summing to $1$, and let
$v \in \Delta_{d-1}$ be a probability vector of $\mathbb{R}^d$. Then the product
$Wv \in \mathbb{R}^K$ is a probability vector, $Wv \in \Delta_{K-1}$: it is the convex combination
$\sum_j v_j W_{\cdot j}$ of the columns of $W$. In particular, for a feature map $\phi$ with values
in $\Delta_{d-1}$, the weights $W\phi(s, a)$ of the linear combination $M(W)$ lie in $\Delta_{K-1}$.

## Sources

- A. Modi, N. Jiang, A. Tewari and S. Singh, *Sample Complexity of Reinforcement Learning using Linearly Combined Model Ensembles*, AISTATS 2020, PMLR 108:2010–2020; arXiv:1910.10597v1, Definition 2.1, where the weights are used as such and the inclusion is not stated.
