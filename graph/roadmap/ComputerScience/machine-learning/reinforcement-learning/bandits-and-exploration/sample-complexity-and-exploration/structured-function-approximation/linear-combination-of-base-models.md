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

## Remarks

The source's claims beyond the statement above. Modi, Jiang, Tewari and Singh specify an MDP $M$ by a tuple
$(\mathcal{S}, \mathcal{A}, P, R, H, P_1)$, with state space $\mathcal{S}$, action space
$\mathcal{A}$, a transition kernel $P : \mathcal{S} \times \mathcal{A} \to \Delta(\mathcal{S})$ for
the dynamics and a per-timestep reward function
$R : \mathcal{S} \times \mathcal{A} \to \Delta([0, 1])$ (Section 2, p. 2), and they assume that in
every MDP they consider, and under every policy, the total reward $\sum_{h=1}^H r_h$ lies in
$[0, 1]$ almost surely (Section 2, p. 3). Their Definition 2.1 (p. 2) takes a model ensemble
$\{M_1, \ldots, M_K\}$ and a feature map $\phi : \mathcal{S} \times \mathcal{A} \to \Delta_{d-1}$,
and defines the models with parameter $W$ by the transition and reward functions
$P^W(\cdot \mid s, a) = \sum_{k=1}^K [W\phi(s, a)]_k P^k(\cdot \mid s, a)$ and
$R^W(\cdot \mid s, a) = \sum_{k=1}^K [W\phi(s, a)]_k R^k(\cdot \mid s, a)$; it writes $M(W)$ for
such a model, next to the set $\mathcal{W}_0 = \{W \in [0, 1]^{K \times d} :
\sum_{i=1}^K W_{ij} = 1 \text{ for all } j \in [d]\}$ (p. 2).

## Sources

- A. Modi, N. Jiang, A. Tewari and S. Singh, *Sample Complexity of Reinforcement Learning using Linearly Combined Model Ensembles*, AISTATS 2020, PMLR 108:2010–2020; arXiv:1910.10597v1, Section 2 and Definition 2.1. The source writes $M(W)$ for parameters $W$ in a set $\mathcal{W}$ that it never defines, in the sentence that defines $\mathcal{W}_0$ (p. 2), and takes base models whose transition and reward laws are probability distributions. The statement above forms $M(W)$ for $W \in \mathcal{W}_0$; here $W$ is any real matrix, a negative weight counting as $0$, and the $\nu^k$ are any measures.
