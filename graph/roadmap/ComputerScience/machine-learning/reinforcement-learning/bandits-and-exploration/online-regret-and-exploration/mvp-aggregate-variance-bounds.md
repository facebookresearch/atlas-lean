# Bounds on the aggregate variances of modified Monotonic Value Propagation

Run [modified Monotonic Value Propagation](modified-monotonic-value-propagation.md) with inputs $S$, $A$, $H$, $K$ and $\delta$ on an MDP of its environment, with $\delta' = \delta/(200SAH^2K^2)$. Write $(s, a) = (s_h^k, a_h^k)$ in each summand, $\sum_{k,h}$ for $\sum_{k=1}^K \sum_{h=1}^H$, $P_{s,a,h}$ for the true transition vector, $e_{s'}$ for the indicator vector of $s'$, $\hat P^k_{s,a,h}$, $b^k_h$ and $V^k_{h+1}$ for the estimates before episode $k$, and $\mathbb{V}(p, v) = \langle p, v^2\rangle - \langle p, v\rangle^2$. Let $B = 4000(\log_2 K)^3\log(3SAH)\log(1/\delta')$, and define

$$
T_2 = \sum_{k,h} b^k_h(s, a),
$$

$$
T_5 = \sum_{k,h} \mathbb{V}\big(\hat P^k_{s,a,h}, V^k_{h+1}\big), \qquad T_6 = \sum_{k,h} \mathbb{V}\big(P_{s,a,h}, V^k_{h+1}\big).
$$

$$
T_7 = \sum_{k,h} \big\langle \hat P^k_{s,a,h} - P_{s,a,h}, (V^k_{h+1})^2\big\rangle, \quad T_8 = \sum_{k,h} \big\langle P_{s,a,h} - e_{s^k_{h+1}}, (V^k_{h+1})^2\big\rangle, \quad T_9 = \sum_{k,h} \max\big\{\big\langle \hat P^k_{s,a,h} - P_{s,a,h}, V^k_{h+1}\big\rangle, 0\big\}.
$$

Suppose that $K \ge 2$ and $K \ge BSAH$. Then with probability at least $1 - 4SAHK\delta'$,

$$
T_5 \le T_7 + T_8 + 2HT_2 + 6KH^2, \qquad T_6 \le 2HT_2 + 6KH^2 + \sqrt{32H^2T_6\log(1/\delta')} + 3H^2\log(1/\delta') + 2HT_9,
$$

$$
|T_8| \le \sqrt{32H^2T_6\log(1/\delta')} + 3H^2\log(1/\delta').
$$

## Expansion

This node states a precise result. A good expansion adds a page for each pending prerequisite below and links it under the dependency sections.

- Proof prerequisite: Freedman's inequality in the form of Lemma 15 of the source, for a martingale $(M_n)$ with $M_0 = 0$ and increments bounded by $c$, an integer $n \ge 1$, $0 < \delta \le 1$ and $0 < \epsilon \le nc^2$: $\Pr\big[|M_n| \ge 2\sqrt{2}\sqrt{\mathrm{Var}_n \log(1/\delta)} + 2\sqrt{\epsilon\log(1/\delta)} + 2c\log(1/\delta)\big] \le 2(\log_2(nc^2/\epsilon) + 1)\delta$, with $\mathrm{Var}_n$ the predictable quadratic variation; for its proof the source refers to Lemma 11 of Z. Zhang, Y. Zhou and X. Ji, "Model-free reinforcement learning: from clipped pseudo-regret to sample complexity", International Conference on Machine Learning (2021), 12653–12662, as listed in the source's references. [Freedman's inequality on a filtered probability space](../../../../../Probability/concentration-inequalities/adaptive-martingale-tail-bounds/freedman-crossing-and-deviation-bounds.md) allows increments with arbitrary laws, as the reward terms need, but bounds the predictable quadratic variation by a fixed number; the form above has $\mathrm{Var}_n$ inside the bound.
- Proof prerequisite: $\mathrm{Var}(X^2) \le 4C^2 \mathrm{Var}(X)$ for a random variable $X$ with $|X| \le C$ almost surely, which the source uses as its Lemma 16.
- Proof prerequisite: Lemma 21 of the source, the reward-estimation bound, for $K \ge 2$: with probability at least $1 - 2SAHK\delta'$, $\sum_{k,h} |\hat r^k_h(s^k_h, a^k_h) - r_h(s^k_h, a^k_h)| \le 4\sqrt{2SAH^2(\log_2 K)\log(1/\delta')}\sqrt{\sum_{k,h} r_h(s^k_h, a^k_h)} + 52SAH^2(\log_2 K)\log(1/\delta')$ and $\sum_{k,h} \hat r^k_h(s^k_h, a^k_h) \le 2\sum_{k,h} r_h(s^k_h, a^k_h) + 60SAH^2(\log_2 K)\log(1/\delta')$.

## Depends on

- [Modified Monotonic Value Propagation](modified-monotonic-value-propagation.md)

## Proof depends on

- [Freedman's maximal inequality for adaptive supermartingales](../../../../../Probability/concentration-inequalities/adaptive-martingale-tail-bounds/freedman-maximal-inequality.md)
- [Freedman's inequality on a filtered probability space](../../../../../Probability/concentration-inequalities/adaptive-martingale-tail-bounds/freedman-crossing-and-deviation-bounds.md)

## Sources

- Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, "Settling the Sample Complexity of Online Reinforcement Learning", *Journal of the ACM* (2025), doi:10.1145/3733592, read in the accepted version arXiv:2307.13586v4, numbering of v4, Lemma 11 with the bounds (38) and its proof (Appendix C.3, through (78)), the terms (34), (35) and (37), the standing assumption (31) of Section 5, and Lemmas 15, 16 and 21 (Appendix A). [arXiv](https://arxiv.org/abs/2307.13586v4)
