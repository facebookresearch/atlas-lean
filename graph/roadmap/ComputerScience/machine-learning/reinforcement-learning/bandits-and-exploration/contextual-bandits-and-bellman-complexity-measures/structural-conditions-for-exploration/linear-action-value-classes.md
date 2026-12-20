# Linear action-value classes for finite-horizon exploration

Consider an undiscounted Markov decision process with horizon $H \ge 1$, a nonempty measurable state space $S$ and nonempty compact action sets $A_t(s)$ that may depend on the stage $t \in \{1,\ldots,H\}$ and state $s$. At an admissible pair $(s,a)$ the reward is a random variable $R_t(s,a)$ with mean $r_t(s,a)$, and the next state has probability law $p_t(\cdot\mid s,a)$. The transition kernel and reward law may vary with $t$.

For a policy $\pi=(\pi_1,\ldots,\pi_H)$ choosing $\pi_t(s)\in A_t(s)$, let $Q_t^\pi(s,a)$ be the expected sum of rewards from stage $t$ through $H$, starting with $a$ in $s$ and following $\pi$ thereafter. Put $V_t^\pi(s)=Q_t^\pi(s,\pi_t(s))$, $V_t^*(s)=\sup_\pi V_t^\pi(s)$ and $Q_t^*(s,a)=\sup_\pi Q_t^\pi(s,a)$. As in the source, assume that the expectations used here exist, that every maximum over an action set used here is attained, and that some policy $\pi^*$ is optimal: $V_t^{\pi^*}=V_t^*$ and $Q_t^{\pi^*}=Q_t^*$ for every $t$.

For each $t$ let $\phi_t$ map admissible pairs into $\mathbb R^{d_t}$, with $d_t$ a positive integer. For a common bound $D\ge 0$ define

$$
\mathcal B_t=\{\theta\in\mathbb R^{d_t}: |\phi_t(s,a)^\top\theta|\le D\text{ for every admissible }(s,a)\}.
$$

The linear action-value class $\mathcal Q_t$ and its associated value class $\mathcal V_t$ are the ranges, for $\theta\in\mathcal B_t$, of the two maps

$$
Q_t(\theta)(s,a)=\phi_t(s,a)^\top\theta,\qquad
V_t(\theta)(s)=\max_{a\in A_t(s)} Q_t(\theta)(s,a).
$$

At stage $H+1$ the only parameter is zero and both functions are identically zero.

## Depends on

- [σ-algebra](../../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Probability measure](../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Expected value of a random variable](../../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Compact subset](../../../../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

None.

## Sources

- A. Zanette, A. Lazaric, M. Kochenderfer and E. Brunskill, [*Learning Near Optimal Policies with Low Inherent Bellman Error*](https://proceedings.mlr.press/v119/zanette20a/zanette20a.pdf), ICML 2020, PMLR 119, §§2–3, pp. 10979–10980, equations (1)–(2); Algorithm 1, line 5, p. 10982, for the terminal convention.
