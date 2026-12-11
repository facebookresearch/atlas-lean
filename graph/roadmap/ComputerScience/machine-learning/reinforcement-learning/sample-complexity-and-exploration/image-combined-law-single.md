# Global convex combinations as linear combinations of base models

Let $\mathcal{S}$ be a
measurable space, $\mathcal{A}$ a set and $K \in \mathbb{N}$, and let the base models
$M_1, \dots, M_K$ have transition laws $P^k(\cdot \mid s, a)$ on $\mathcal{S}$ and reward laws
$R^k(\cdot \mid s, a)$ on $[0, 1]$. For $d = 1$ and the constant feature map $\phi \equiv 1$, the
only point of $\Delta_0$, the models $M(W)$, $W \in \mathcal{W}_0$, are exactly the global convex
combinations of the base models: their laws $(P^W, R^W)$ range over the pairs
$\big( \sum_k w_k P^k, \sum_k w_k R^k \big)$ with constant weights $w \in \Delta_{K-1}$.

## Sources

- A. Modi, N. Jiang, A. Tewari and S. Singh, *Sample Complexity of Reinforcement Learning using Linearly Combined Model Ensembles*, AISTATS 2020, PMLR 108:2010–2020; arXiv:1910.10597v1, Example 2.2 and the paragraph before it, where $W$ becomes a $K \times 1$ stochastic vector.
