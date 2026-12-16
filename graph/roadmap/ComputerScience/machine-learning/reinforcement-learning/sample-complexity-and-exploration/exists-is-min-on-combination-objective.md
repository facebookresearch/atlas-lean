# Approximation error of a linear combination of base models is attained

Let
$\mathcal{S}$ be a measurable space, $\mathcal{A}$ a set and $K, d \in \mathbb{N}$ with $K \ge 1$.
Let $M^\ast$ have transition laws $P^\ast(\cdot \mid s, a)$ on $\mathcal{S}$ and reward laws
$R^\ast(\cdot \mid s, a)$ on $[0, 1]$, let the base models $M_1, \dots, M_K$ have transition laws
$P^k(\cdot \mid s, a)$ and reward laws $R^k(\cdot \mid s, a)$, all of them probability measures,
and let $\phi : \mathcal{S} \times \mathcal{A} \to \Delta_{d-1}$ be a feature map into the
probability simplex. Then the infimum $\theta$ over $W \in \mathcal{W}_0$ of the objective
$\sup_{(s, a)} \big( \lVert P^\ast(\cdot \mid s, a) - P^W(\cdot \mid s, a) \rVert_{TV} +
\lVert R^\ast(\cdot \mid s, a) - R^W(\cdot \mid s, a) \rVert_{TV} \big)$, with $\mathcal{W}_0$ the
real $K \times d$ matrices with entries in $[0, 1]$ whose columns sum to $1$ and
$\lVert \cdot \rVert_{TV}$ the total variation norm, is a minimum: some $W^\ast \in \mathcal{W}_0$
minimizes the objective over $\mathcal{W}_0$, and its value there is $\theta$.

## Sources

- A. Modi, N. Jiang, A. Tewari and S. Singh, *Sample Complexity of Reinforcement Learning using Linearly Combined Model Ensembles*, AISTATS 2020, PMLR 108:2010–2020; arXiv:1910.10597v1, Eqs. (1)–(2) and the sentence after them, which define $\theta$ as a minimum and $W^\ast$ as a parameter attaining it, without a proof that the minimum exists.
