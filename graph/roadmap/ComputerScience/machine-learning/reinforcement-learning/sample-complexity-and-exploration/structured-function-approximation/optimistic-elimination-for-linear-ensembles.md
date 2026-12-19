# Optimistic elimination for linearly combined model ensembles

Let $K,d,H$ be positive integers. The true episodic Markov decision process $M^\ast$ and the $K$ known base processes $M_k$ share a state space $\mathcal S$, an action space $\mathcal A$, horizon $H$ and initial law $P_1$. The given feature map $\phi$ assigns each state-action pair a probability vector of length $d$. Start with the set $\mathcal W_0$ of nonnegative $K\times d$ matrices with each column summing to one. For $W\in\mathcal W_0$, the weights $W\phi(s,a)$ mix the base transition laws and the base reward laws at $(s,a)$ to give $M(W)$. The class's approximation error $\theta$ for $M^\ast$ is given.

A policy $\pi$ chooses the action $\pi_h(s)$ in state $s$ at stage $h$. Write $v_M^\pi$ for its expected total reward in $M$ from $P_1$. Assume that in all processes considered, including every $M(W)$, this total reward lies in $[0,1]$ almost surely under every policy. For each $W$, planning supplies an optimal policy $\pi_W$, its value $v_W=v_{M(W)}^{\pi_W}$ and its expected remaining reward $V_{W,h}(s)$ from state $s$ at stage $h$, with $V_{W,H+1}=0$.

For accuracy $0<\varepsilon\le 1$ and failure probability $0<\delta<1$, let $n_{\mathrm{eval}}$ and $n$ be the positive integer batch sizes. The confidence parameter $\delta$ enters through these sizes. At each iteration $t=1,2,\ldots$, use the following rule.

**Plan and test.** An optimistic planning oracle returns in one call a maximizer $W_t$ of $v_W$ over the current version space $\mathcal W_{t-1}$. This step requires a nonempty space. Put $\pi_t=\pi_{W_t}$ and $V_{t,h}=V_{W_t,h}$. Run $\pi_t$ for $n_{\mathrm{eval}}$ independent episodes in $M^\ast$. Let $\hat v_t$ be the sample mean of their total rewards. Return $\pi_t$ and stop if

$$
v_{W_t}-\hat v_t\le \frac{3\varepsilon}{4}+(3\sqrt{dK}+1)H\theta.
$$

**Explore.** Otherwise collect $n$ fresh independent episodes of $\pi_t$ in $M^\ast$. Write $s_h^{(i)},a_h^{(i)},r_h^{(i)}$ for the state, action and reward at stage $h$ of episode $i$ in this batch, $h=1,\ldots,H$. Define a vector $b_{t,h}(s,a)$ of length $K$ by

$$
[b_{t,h}(s,a)]_k=\mathbb E_{M_k}[r+V_{t,h+1}(s')\mid s,a],
$$

where $r$ and $s'$ are the reward and next state. Form the matrix and scalar

$$
\hat Z_t=\frac1n\sum_{i=1}^n\sum_{h=1}^H
b_{t,h}(s_h^{(i)},a_h^{(i)})\,\phi(s_h^{(i)},a_h^{(i)})^\top,
$$

$$
\hat y_t=\frac1n\sum_{i=1}^n\sum_{h=1}^H
\big(r_h^{(i)}+V_{t,h+1}(s_{h+1}^{(i)})\big).
$$

The term with $h=H$ is $r_H^{(i)}$, since $V_{t,H+1}=0$; no state $s_{H+1}^{(i)}$ is observed.

**Eliminate.** With $\langle W,Z\rangle=\operatorname{tr}(W^\top Z)$, continue with

$$
\mathcal W_t=\left\{W\in\mathcal W_{t-1}:
\left|\hat y_t-\langle W,\hat Z_t\rangle\right|
\le \frac{\varepsilon}{12\sqrt{dK}}+H\theta\right\}.
$$

## Depends on

- [Episodic MDP with total reward in the unit interval](../is-normalized-episodic-mdp.md)
- [Linear combination of base models](linear-combination-of-base-models.md)
- [Parameter set of a linear combination of base models](../combination-params.md)
- [Linear combination of base models with feature-dependent weights](../combined-law.md)
- [Approximation error of a linear combination of base models](../combination-error.md)

## Proof depends on

None.

## Sources

- A. Modi, N. Jiang, A. Tewari and S. Singh, [*Sample Complexity of Reinforcement Learning using Linearly Combined Model Ensembles*](https://proceedings.mlr.press/v108/modi20a/modi20a.pdf), AISTATS 2020, PMLR 108, §2 (Definition 2.1 and (1), (2)), §4 (Algorithm 1, (8) to (13), Assumption 4.4 and the planning discussion), and the opening of §5 for the given $\theta$. The mean in (3) is over the episodes of line 4, as in [the proceedings supplement](https://proceedings.mlr.press/v108/modi20a/modi20a-supp.pdf), Lemma A.8. The reward index follows (9) and Lemma A.9 rather than the $h+1$ printed in (5).
- A. Modi, N. Jiang, A. Tewari and S. Singh, [*Sample Complexity of Reinforcement Learning using Linearly Combined Model Ensembles*](https://arxiv.org/abs/1910.10597v1), arXiv:1910.10597v1 (2019), §4, Algorithm 1, (9) to (14) and Assumption 4.4. In this version the observed target is (10).
