# Linear combination of base models

Given $K$ base MDPs and a feature map into the simplex $\Delta_{d-1}$, the linearly combined model with parameter $W$ mixes the base transition and reward laws with state-action dependent weights $W\phi(s,a) \in \Delta_{K-1}$. The true environment is assumed to be such a mixture, exactly or up to a total-variation ($\ell_1$) error $\theta$.

**Setting.** Episodic MDPs $(\mathcal{S}, \mathcal{A}, P, R, H, P_1)$ with transition kernel $P : \mathcal{S}\times\mathcal{A} \to \Delta(\mathcal{S})$, reward law $R : \mathcal{S}\times\mathcal{A} \to \Delta([0,1])$, horizon $H$, initial distribution $P_1$, and total reward $\sum_{h=1}^H r_h \in [0,1]$ almost surely under every policy. The learner is given base models $M_1, \dots, M_K$ sharing $\mathcal{S}, \mathcal{A}, H, P_1$ and differing in $(P^k, R^k)$, and a feature map $\phi : \mathcal{S} \times \mathcal{A} \to \Delta_{d-1}$, the probability simplex in $\mathbb{R}^d$.

**Definition.** For

$$
W \in \mathcal{W}_0 = \Big\{ W \in [0,1]^{K \times d} : \sum_{i=1}^{K} W_{ij} = 1 \text{ for all } j \in [d] \Big\},
$$

the model $M(W)$ has

$$
P^W(\cdot \mid s,a) = \sum_{k=1}^{K} [W\phi(s,a)]_k\, P^k(\cdot \mid s,a), \qquad R^W(\cdot \mid s,a) = \sum_{k=1}^{K} [W\phi(s,a)]_k\, R^k(\cdot \mid s,a).
$$

Since the columns of $W$ and the vector $\phi(s,a)$ are probability vectors, $W\phi(s,a) \in \Delta_{K-1}$, and the transition and reward laws of $M(W)$ are probability measures, $P^W(\cdot\mid s,a)\in\Delta(\mathcal S)$ and $R^W(\cdot\mid s,a)\in\Delta([0,1])$. **The page assumes, as the source does for all MDPs of interest, that the total reward of $M(W)$ lies in $[0,1]$ almost surely under every policy.** The *approximation error* of the class for the true environment $M^\ast = (P^\ast, R^\ast)$ is

$$
\theta = \min_{W \in \mathcal{W}_0} \sup_{(s,a)} \Big( \lVert P^\ast(\cdot\mid s,a) - P^W(\cdot\mid s,a) \rVert_1 + \lVert R^\ast(\cdot\mid s,a) - R^W(\cdot\mid s,a) \rVert_1 \Big),
$$

attained at $W^\ast$; $\theta = 0$ is the realizable case $M^\ast = M(W^\ast)$. For a difference of two probability measures, $\lVert \nu_1 - \nu_2 \rVert_1 = 2\sup_B |\nu_1(B) - \nu_2(B)| = 2\,d_{TV}(\nu_1,\nu_2)$ is the total variation norm, which is $\sum_x |\nu_1(x) - \nu_2(x)|$ for discrete laws; the source writes $\lVert\cdot\rVert_1$ also for reward laws on $[0,1]$, which may be continuous. The source writes the minimum over an undefined $\mathcal{W}$; its parameter set is $\mathcal{W}_0$.

**Special cases.** With $d = 1$ and $\phi \equiv 1$ the class is the set of global convex combinations of the base models. With $\phi$ the indicator vector of a partition $\{\mathcal{X}_i\}$ of $\mathcal{S}\times\mathcal{A}$, the mixing weights are constant on each cell.

## Remarks

**The source's version.** Modi, Jiang, Tewari and Singh write: "An MDP $M$ is specified by a tuple $(\mathcal{S}, \mathcal{A}, P, R, H, P_1)$, where $\mathcal{S}$ is the state space and $\mathcal{A}$ is the action space. $P$ denotes the transition kernel describing the system dynamics $P : \mathcal{S} \times \mathcal{A} \to \Delta(\mathcal{S})$ and $R$ is the per-timestep reward function $R : \mathcal{S} \times \mathcal{A} \to \Delta([0, 1])$." Their Definition 2.1 reads: "For given model ensemble $\{M_1, \ldots, M_K\}$ and the feature map $\phi : \mathcal{S} \times \mathcal{A} \to \Delta_{d-1}$, we consider models parametrized by $W$ with the following transition and reward functions:" $P^W(\cdot\mid s,a) = \sum_{k=1}^K [W\phi(s,a)]_k P^k(\cdot\mid s,a)$ and $R^W(\cdot\mid s,a) = \sum_{k=1}^K [W\phi(s,a)]_k R^k(\cdot\mid s,a)$. They add: "We assume that the total reward $\sum_{h=1}^H r_h$ lies in $[0, 1]$ almost surely in all MDPs of interest and under all policies." (Section 2). The source does not say whether the models $M(W)$ keep this bound; the statement above assumes it for them, as the source does for all MDPs of interest.

## Depends on

- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Total variation distance between finite measures](../../../../../Probability/convergence-of-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

None.

## Expansion

For a function $f$ on next states, $\mathbb{E}_{M(W)}[r + f(s') \mid s,a] = [W\phi(s,a)]^{\mathsf T}\bar V(s,a)$, where $\bar V(s,a)_k = \mathbb{E}_{M_k}[r + f(s') \mid s,a]$. This bilinear form in $W$ and $\phi$ is what makes the class learnable with sample complexity independent of $|\mathcal{S}|$ and $|\mathcal{A}|$. Like the [linear mixture MDP](linear-mixture-mdp.md), it is a model class with a finite-dimensional unknown; here the weights depend on $(s,a)$ through $\phi$ and must form a convex combination.

## Sources

- A. Modi, N. Jiang, A. Tewari and S. Singh, "Sample Complexity of Reinforcement Learning using Linearly Combined Model Ensembles", *Proceedings of the Twenty Third International Conference on Artificial Intelligence and Statistics* (AISTATS 2020), PMLR 108:2010–2020, <https://proceedings.mlr.press/v108/modi20a.html>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1910.10597v1.
- A. Modi, N. Jiang, A. Tewari and S. Singh, "Sample Complexity of Reinforcement Learning using Linearly Combined Model Ensembles", preprint arXiv:1910.10597v1 (2019), Section 2 (setting and notation, and the assumption on the total reward), Definition 2.1, Examples 2.2–2.3, Eqs. (1)–(2), <https://arxiv.org/abs/1910.10597v1>.
