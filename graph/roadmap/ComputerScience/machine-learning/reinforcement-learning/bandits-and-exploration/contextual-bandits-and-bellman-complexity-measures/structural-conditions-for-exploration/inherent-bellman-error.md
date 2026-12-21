# Inherent Bellman error of linear action-value classes

Fix a horizon $H$ and linear action-value classes $\mathcal Q_t$ with parameter sets $\mathcal B_t$ and associated value functions $V_t(\theta)$. For stage $t$, parameter $\eta\in\mathcal B_{t+1}$ and admissible state and action $(s,a)$, the Bellman backup is

$$
(\mathcal T_t Q_{t+1}(\eta))(s,a)
= r_t(s,a)+\mathbb E_{s'\sim p_t(\cdot\mid s,a)} V_{t+1}(\eta)(s').
$$

Here $r_t$ is the mean reward, $p_t$ the transition kernel, and $V_{t+1}(\eta)$ maximizes $Q_{t+1}(\eta)$ over the next actions. At $t=H$ the continuation is zero.

The **inherent Bellman error** is the worst, over stages and next-stage parameters, of the best uniform approximation error for this backup in the current class:

$$
\mathcal I=\max_{1\le t\le H}\;
\sup_{\eta\in\mathcal B_{t+1}}\;
\inf_{\theta\in\mathcal B_t}\;
\sup_{s\in S,\ a\in A_t(s)}
\left|\phi_t(s,a)^\top\theta-(\mathcal T_t Q_{t+1}(\eta))(s,a)\right|.
$$

A single $\theta$ approximates the backup at all admissible pairs for that $t$ and $\eta$. The class used in the backup has neither clipping nor an exploration bonus.

## Depends on

- [Linear action-value classes for finite-horizon exploration](linear-action-value-classes.md)
- [Expected value of a random variable](../../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

None.

## Sources

- A. Zanette, A. Lazaric, M. Kochenderfer and E. Brunskill, [*Learning Near Optimal Policies with Low Inherent Bellman Error*](https://proceedings.mlr.press/v119/zanette20a/zanette20a.pdf), ICML 2020, PMLR 119, end of §2 and §3, Definition 1 and the following paragraph, p. 10980. See also [arXiv:2003.00153v3](https://arxiv.org/pdf/2003.00153v3), Definition 1, p. 3.
