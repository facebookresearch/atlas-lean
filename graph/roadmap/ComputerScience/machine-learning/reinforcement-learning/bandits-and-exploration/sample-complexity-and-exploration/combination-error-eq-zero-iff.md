# Zero approximation error of a linear combination of base models is realizability

Let
$\mathcal{S}$ be a measurable space, $\mathcal{A}$ a set and $K, d \in \mathbb{N}$ with $K \ge 1$.
Let $M^\ast$ have transition laws $P^\ast(\cdot \mid s, a)$ on $\mathcal{S}$ and reward laws
$R^\ast(\cdot \mid s, a)$ on $[0, 1]$, let the base models $M_1, \dots, M_K$ have transition laws
$P^k(\cdot \mid s, a)$ and reward laws $R^k(\cdot \mid s, a)$, all of them probability measures,
and let $\phi : \mathcal{S} \times \mathcal{A} \to \Delta_{d-1}$ be a feature map into the
probability simplex. Let $\theta$ be the approximation error, the infimum over $W \in \mathcal{W}_0$
of $\sup_{(s, a)} \big( \lVert P^\ast(\cdot \mid s, a) - P^W(\cdot \mid s, a) \rVert_{TV} +
\lVert R^\ast(\cdot \mid s, a) - R^W(\cdot \mid s, a) \rVert_{TV} \big)$. Then $\theta = 0$ if and
only if the true model is realizable, $M^\ast = M(W)$ for some $W \in \mathcal{W}_0$, that is
$P^\ast(\cdot \mid s, a) = P^W(\cdot \mid s, a)$ and
$R^\ast(\cdot \mid s, a) = R^W(\cdot \mid s, a)$ for all $(s, a)$. Moreover, for every
$W^\ast \in \mathcal{W}_0$ that attains $\theta$, $\theta = 0$ if and only if
$M^\ast = M(W^\ast)$.

## Sources

- A. Modi, N. Jiang, A. Tewari and S. Singh, *Sample Complexity of Reinforcement Learning using Linearly Combined Model Ensembles*, AISTATS 2020, PMLR 108:2010–2020; arXiv:1910.10597v1, the sentences after Eqs. (1)–(2): the case $\theta = 0$ is the realizable setting $M^\ast = M(W^\ast)$ for some $W^\ast$.
