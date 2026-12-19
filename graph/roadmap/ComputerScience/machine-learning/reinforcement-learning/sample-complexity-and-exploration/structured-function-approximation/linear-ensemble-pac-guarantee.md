# PAC guarantee for optimistic elimination in linear ensembles

Let $K,d,H$ be positive integers. Consider optimistic elimination with $K$ known base models and a known feature map $\phi$ from state-action pairs to probability vectors of length $d$. The true environment $M^\ast$ and the base models have common state and action spaces $\mathcal S,\mathcal A$, horizon $H$ and initial law $P_1$. For a nonnegative $K\times d$ matrix $W$ with unit column sums, $M(W)$ uses weights $W\phi(s,a)$ at $(s,a)$. Write $\mathcal W_0$ for the set of these matrices.

Assume almost sure total reward in $[0,1]$ for every policy in every process under consideration, including all $M(W)$. The algorithm has the optimistic planning oracle and can compute an optimal policy and its value function for each $M(W)$.

For each $W$, take the supremum over $(s,a)$ of the sum of the $\ell_1$ distances from the true transition and reward laws to their counterparts in $M(W)$. The minimum of this quantity over $\mathcal W_0$ is the given error $\theta$. The realizable case is $M^\ast=M(W^\ast)$ for some $W^\ast\in\mathcal W_0$, or equivalently $\theta=0$. The guarantee also covers $\theta>0$.

For $0<\varepsilon\le 1$ and $0<\delta<1$, set

$$
T=\frac{dK}{\log(5/3)}\log\frac{2\sqrt{2K}\,H}{\varepsilon}.
$$

Run optimistic elimination with the following numbers of episodes per evaluation and exploration batch, respectively (round sample counts up to integers):

$$
n_{\mathrm{eval}}=\frac{32H^2}{\varepsilon^2}\log\frac{4T}{\delta},
\qquad n=\frac{1800d^2KH^2}{\varepsilon^2}\log\frac{8dKT}{\delta}.
$$

The source claims the following. It is not settled under the hypotheses above: the proof needs a bound on base-model continuation values at the states that $M^\ast$ visits, which these hypotheses do not give (first item under Expansion). With probability at least $1-\delta$, the algorithm stops after at most

$$
\widetilde O\!\left(\frac{d^3K^2H^2}{\varepsilon^2}\log\frac{dKH}{\delta}\right)
$$

trajectories in $M^\ast$ and outputs a policy $\pi$ satisfying

$$
v_{M^\ast}^{\pi}\ge v^\ast-\varepsilon-(3\sqrt{dK}+2)H\theta.
$$

Here $v_{M^\ast}^{\pi}$ is the expected total reward from $P_1$ in $M^\ast$, and $v^\ast$ is its maximum over policies. The trajectory bound suppresses logarithmic factors, has no dependence on $|\mathcal S|$ or $|\mathcal A|$, and does not bound planning time.

## Remarks

The source's claims beyond the statement above.

- For [Partition features of a linear combination of base models](../partition-feature.md) with $d$ cells, Modi et al., Corollary 4.2, give the same trajectory bound.
- For [Global convex combinations as linear combinations of base models](../image-combined-law-single.md), $d=1$ and $\phi\equiv 1$. Modi et al., Corollary 4.3, give a trajectory bound of $\widetilde O((K^2H^2/\varepsilon^2)\log(KH/\delta))$.
- Both corollaries rest on the proof of Theorem 4.1 and share its open steps listed under Expansion.
- Modi et al., §4, discussion after Assumption 4.4, describe bilinear, nonconvex constraints in optimistic planning even for finite state and action spaces.

## Expansion

- Supply the bound on continuation values. The proof takes the vectors of base-model continuation values $\mathbb E_{M_k}[r_h+V_{W,h+1}(s_{h+1})\mid s_h,a_h]$ in $[0,1]^K$ at the states that $M^\ast$ visits (proceedings supplement, Lemma A.3 and the proof of Lemma A.9). The normalisation above bounds total rewards only from $P_1$, and a state that $M^\ast$ reaches but no $M(W)$ reaches from $P_1$ can carry continuation values in $M(W)$ up to $H$. State and use a hypothesis that bounds these values, such as total reward in $[0,1]$ from every state and stage in every $M(W)$, or keep the guarantee open. Enlarging the logarithm in $T$ does not address this step.
- Settle the number of exploration iterations. The union bound in the proceedings supplement, §A.2, uses the $T$ printed in Theorem 4.1 and (26). Taking logarithms in the volume comparison displayed just before (26) gives only $T\le dK\log(2\sqrt2\,d\sqrt K H/\varepsilon)/\log(5/3)$, with an extra factor $d$ inside the logarithm, and Lemma A.7 prints a third value, $dK\log(2d\sqrt K H/\varepsilon)/\log(5/3)$. Prove the count with the printed $T$, or restate the guarantee with the larger $T$ in the sample sizes.
- Separate the remaining proof steps listed on [Error estimates and elimination bounds for linear ensembles](linear-ensemble-elimination-bounds.md).

## Depends on

- [Episodic MDP with total reward in the unit interval](../is-normalized-episodic-mdp.md)
- [Linear combination of base models](linear-combination-of-base-models.md)
- [Parameter set of a linear combination of base models](../combination-params.md)
- [Linear combination of base models with feature-dependent weights](../combined-law.md)
- [Approximation error of a linear combination of base models](../combination-error.md)
- [Approximation error of a linear combination of base models is attained](../exists-is-min-on-combination-objective.md)
- [Zero approximation error of a linear combination of base models is realizability](../combination-error-eq-zero-iff.md)
- [Optimistic elimination for linearly combined model ensembles](optimistic-elimination-for-linear-ensembles.md)

## Proof depends on

- [Error estimates and elimination bounds for linear ensembles](linear-ensemble-elimination-bounds.md)
- [Countable subadditivity of a measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)

## Sources

- A. Modi, N. Jiang, A. Tewari and S. Singh, [*Sample Complexity of Reinforcement Learning using Linearly Combined Model Ensembles*](https://proceedings.mlr.press/v108/modi20a/modi20a.pdf), AISTATS 2020, PMLR 108, §2, Examples 2.2 and 2.3, (1) and (2); §4, Algorithm 1, Theorem 4.1 (14), Corollaries 4.2 and 4.3 (15), (16), and Assumption 4.4 with its discussion. See also [the proceedings supplement](https://proceedings.mlr.press/v108/modi20a/modi20a-supp.pdf), Appendix A, especially the stopping case in the proof of Lemma A.5 and the union bound in §A.2.
- A. Modi, N. Jiang, A. Tewari and S. Singh, [*Sample Complexity of Reinforcement Learning using Linearly Combined Model Ensembles*](https://arxiv.org/abs/1910.10597v1), arXiv:1910.10597v1 (2019), §4, Theorem 4.1 (15), Corollaries 4.2 and 4.3 (16), (17), and Assumption 4.4.
