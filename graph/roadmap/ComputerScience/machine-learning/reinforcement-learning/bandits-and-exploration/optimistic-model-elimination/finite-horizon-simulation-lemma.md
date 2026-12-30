# Finite-horizon simulation lemma for contextual decision processes

Let $M$ be a candidate model and $M^\star$ the true model of a contextual decision process with
positive integer horizon $H$. They share a measurable context space partitioned into measurable
levels $\mathcal X_1,\ldots,\mathcal X_{H+1}$, a finite nonempty discrete action set and an
initial law $P_0$ on $\mathcal X_1$. In each model, given the current context and action, the
reward and the next context are drawn independently from measurable kernels. For $1\le h\le H$,
a transition from $\mathcal X_h$ lands in $\mathcal X_{h+1}$ almost surely. Rewards lie in $[0,1]$
and their sum is at most one almost surely under every measurable deterministic policy.

Write $Q_M$ and $V_M$ for the optimal action value and value in $M$, both zero on the terminal
level. Fix a measurable deterministic policy $\pi_M$ with $Q_M(x,\pi_M(x))=V_M(x)$ at every
context $x$. Let $v_M=\mathbb E_{x\sim P_0}[V_M(x)]$. Run $\pi_M$ in $M^\star$ from $P_0$,
with contexts $x_1,\ldots,x_{H+1}$ and rewards $r_1,\ldots,r_H$. Put $a_h=\pi_M(x_h)$ for
$1\le h\le H+1$, including the terminal context where no action is taken. With expectations
under this run, let $v^{\pi_M}=\mathbb E[\sum_{h=1}^H r_h]$ and, for $1\le h\le H$, let

$$
\mathcal E_B(M,M,h)=\mathbb E\big[Q_M(x_h,a_h)-r_h-Q_M(x_{h+1},a_{h+1})\big].
$$

Then the prediction error is the sum of the average Bellman errors:

$$
v_M-v^{\pi_M}=\sum_{h=1}^H \mathcal E_B(M,M,h).
$$

## Depends on

- [Model with measurable kernels](../sample-complexity-and-exploration/witness-rank-of-measurable-kernel-models/model.md)
- [Measurable contextual decision process](../sample-complexity-and-exploration/witness-rank-of-measurable-kernel-models/is-contextual-decision-process.md)
- [Optimal value in a measurable-kernel model](../sample-complexity-and-exploration/witness-rank-of-measurable-kernel-models/optimal-value.md)
- [Optimal action value in a measurable-kernel model](../sample-complexity-and-exploration/witness-rank-of-measurable-kernel-models/optimal-action-value.md)
- [Optimal policy of a measurable-kernel model](../sample-complexity-and-exploration/witness-rank-of-measurable-kernel-models/is-optimal-policy-2.md)
- [Accumulated-reward law of a measurable-kernel model](../sample-complexity-and-exploration/witness-rank-of-measurable-kernel-models/accumulated-reward-law.md)
- [Average Bellman error of a measurable-kernel model](../sample-complexity-and-exploration/witness-rank-of-measurable-kernel-models/average-bellman-error.md)

## Proof depends on

- [Integrals against a measure composed with a kernel](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/integral-bind.md)

## Sources

Lemma 10:

- W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, "Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free Approaches", Conference on Learning Theory (COLT 2019), PMLR 99:2898–2933. Numbers from arXiv:1811.08540v3: Algorithm 1 with Eqs. (5)–(6) and the computational discussion, Theorem 6, Theorem 7, Appendix A (Lemmas 9–17), Appendix F (unknown witness rank). <https://arxiv.org/abs/1811.08540v3>
