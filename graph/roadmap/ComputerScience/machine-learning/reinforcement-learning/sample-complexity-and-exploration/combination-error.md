# Approximation error of a linear combination of base models

Let $\mathcal{S}$ be a
measurable space, $\mathcal{A}$ a set and $K, d \in \mathbb{N}$. For a true model $M^\ast$ with
transition laws $P^\ast(\cdot \mid s, a)$ on $\mathcal{S}$ and reward laws $R^\ast(\cdot \mid s, a)$
on $[0, 1]$, base models with laws $P^k$ and $R^k$, $k \in [K]$, and a feature map
$\phi : \mathcal{S} \times \mathcal{A} \to \Delta_{d-1}$, the approximation error of the linear
combinations $M(W)$ is

$$
\theta = \inf_{W \in \mathcal{W}_0} \sup_{(s, a) \in \mathcal{S} \times \mathcal{A}} \Big(
\lVert P^\ast(\cdot \mid s, a) - P^W(\cdot \mid s, a) \rVert_{TV} +
\lVert R^\ast(\cdot \mid s, a) - R^W(\cdot \mid s, a) \rVert_{TV} \Big),
$$

where $\mathcal{W}_0$ is the set of real $K \times d$ matrices with entries in $[0, 1]$ whose
columns sum to $1$, $P^W$ and $R^W$ are the laws of $M(W)$, and $\lVert \nu_1 - \nu_2 \rVert_{TV}$
is the total variation norm of the difference of two finite measures (Mathlib's `tvDist`, $0$ if
one of them is not finite). The supremum and the infimum are taken in $\mathbb{R}$: the supremum is
$0$ when $\mathcal{S} \times \mathcal{A}$ is empty or the family is not bounded above, and the
infimum is $0$ when $\mathcal{W}_0$ is empty.

## Sources

- A. Modi, N. Jiang, A. Tewari and S. Singh, *Sample Complexity of Reinforcement Learning using Linearly Combined Model Ensembles*, AISTATS 2020, PMLR 108:2010–2020; arXiv:1910.10597v1, Eqs. (1)–(2), which write the norms as $\lVert \cdot \rVert_1$ and the infimum as a minimum over the parameter set $\mathcal{W}$.
