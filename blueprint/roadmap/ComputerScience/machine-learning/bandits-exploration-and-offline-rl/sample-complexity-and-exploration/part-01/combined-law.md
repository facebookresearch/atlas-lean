# Linear combination of base models with feature-dependent weights

Let $\mathcal{S}$ and
$\mathcal{A}$ be sets, $\Omega$ a measurable space and $K, d \in \mathbb{N}$. Let
$\nu^1, \dots, \nu^K$ assign to each pair $(s, a) \in \mathcal{S} \times \mathcal{A}$ a measure
$\nu^k(\cdot \mid s, a)$ on $\Omega$, let $\phi : \mathcal{S} \times \mathcal{A} \to \Delta_{d-1}$
be a feature map into the probability simplex of $\mathbb{R}^d$ and let $W$ be a real
$K \times d$ matrix. The linear combination of the $\nu^k$ with parameter $W$ is, for each pair
$(s, a)$, the measure

$$
\nu^W(\cdot \mid s, a) = \sum_{k=1}^{K} \max\big([W\phi(s, a)]_k, 0\big) \,
\nu^k(\cdot \mid s, a)
$$

on $\Omega$, where $W\phi(s, a) \in \mathbb{R}^K$ is the product of $W$ and the vector
$\phi(s, a)$: a negative weight counts as $0$. Applied to the transition laws $P^k$ on
$\mathcal{S}$ and the reward laws $R^k$ on $[0, 1]$ of base models $M_1, \dots, M_K$, it gives,
for $W$ in the set $\mathcal{W}_0$ of real $K \times d$ matrices with entries in $[0, 1]$ whose
columns sum to $1$, the measures $P^W$ and $R^W$ that define the model $M(W)$.

## Sources

- A. Modi, N. Jiang, A. Tewari and S. Singh, *Sample Complexity of Reinforcement Learning using Linearly Combined Model Ensembles*, AISTATS 2020, PMLR 108:2010–2020; arXiv:1910.10597v1, Definition 2.1, which takes $W \in \mathcal{W}_0$.
