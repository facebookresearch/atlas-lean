# Laws of a linear combination of base models are probability measures

Let $\mathcal{S}$ and
$\mathcal{A}$ be sets, $\Omega$ a measurable space and $K, d \in \mathbb{N}$, let
$\nu^1, \dots, \nu^K$ assign to each pair $(s, a) \in \mathcal{S} \times \mathcal{A}$ probability
measures $\nu^k(\cdot \mid s, a)$ on $\Omega$, let $\phi : \mathcal{S} \times \mathcal{A} \to
\Delta_{d-1}$ be a feature map into the probability simplex and let $W \in [0,1]^{K \times d}$
have columns summing to $1$. Then for every pair $(s, a)$ the law
$\nu^W(\cdot \mid s, a) = \sum_{k} [W\phi(s, a)]_k \, \nu^k(\cdot \mid s, a)$ is a probability
measure. Applied to transition laws on $\mathcal{S}$ and to reward laws on $[0, 1]$, this makes the
laws of $M(W)$ transition and reward laws again.

## Sources

- A. Modi, N. Jiang, A. Tewari and S. Singh, *Sample Complexity of Reinforcement Learning using Linearly Combined Model Ensembles*, AISTATS 2020, PMLR 108:2010–2020; arXiv:1910.10597v1, Definition 2.1, where the laws of $M(W)$ are used as such and this is not stated.
