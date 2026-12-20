# Value decomposition along an episode of modified Monotonic Value Propagation

Run [modified Monotonic Value Propagation](modified-monotonic-value-propagation.md), and use its notation: $V^k_h$, $\hat P^k_{s,a,h}$, $\hat r^k_h$ and $b^k_h$ are the estimates before episode $k$, $V^k_{H+1} \equiv 0$, $(s_h^k, a_h^k)$ is the state-action pair at step $h$ of episode $k$, $P_{s,a,h}$ is the true transition vector of $(s, a, h)$, and $e_{s'}$ is the indicator vector of the state $s'$. Then for every episode $1 \le k \le K$, with $(s, a) = (s_h^k, a_h^k)$ in the $h$-th summand,

$$
V^k_1(s^k_1) \le \sum_{h=1}^{H} \Big( \big\langle \hat P^k_{s,a,h} - P_{s,a,h},\ V^k_{h+1} \big\rangle + b^k_h(s, a) + \hat r^k_h(s, a) + \big\langle P_{s,a,h} - e_{s^k_{h+1}},\ V^k_{h+1} \big\rangle \Big).
$$

## Depends on

- [Modified Monotonic Value Propagation](modified-monotonic-value-propagation.md)

## Proof depends on

None.

## Proof outline

The inequality holds for every realization: it uses only $V^k_h(s^k_h) = Q^k_h(s^k_h, a^k_h) \le \hat r^k_h(s^k_h, a^k_h) + \langle \hat P^k_{s^k_h,a^k_h,h}, V^k_{h+1}\rangle + b^k_h(s^k_h, a^k_h)$, since the action is greedy for $Q^k$, applied for $h = 1, \dots, H$ and summed.

## Sources

- Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, "Settling the Sample Complexity of Online Reinforcement Learning", *Journal of the ACM* (2025), doi:10.1145/3733592, read in the accepted version arXiv:2307.13586v4, numbering of v4, Lemma 9 and its proof (Section 5). [arXiv](https://arxiv.org/abs/2307.13586v4)
