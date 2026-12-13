# Bounds on the bonus, transition and reward terms of modified Monotonic Value Propagation

Run [modified Monotonic Value Propagation](modified-monotonic-value-propagation.md) with inputs $S$, $A$, $H$, $K$ and $\delta$ on an MDP of its environment, with $\delta' = \delta/(200SAH^2K^2)$. Write $(s, a) = (s_h^k, a_h^k)$ in each summand, $\sum_{k,h}$ for $\sum_{k=1}^K \sum_{h=1}^H$, $P_{s,a,h}$ for the true transition vector, $e_{s'}$ for the indicator vector of $s'$, $\hat P^k_{s,a,h}$, $\hat r^k_h$, $b^k_h$ and $V^k_{h+1}$ for the estimates before episode $k$, $\pi^k$ for the policy played in episode $k$, $V^{\pi}_1$ for its value under the random rewards, and $\mathbb{V}(p, v) = \langle p, v^2\rangle - \langle p, v\rangle^2$. Let $B = 4000(\log_2 K)^3\log(3SAH)\log(1/\delta')$, and define

$$
T_2 = \sum_{k,h} b^k_h(s, a), \quad T_3 = \sum_{k,h} \big\langle P_{s,a,h} - e_{s^k_{h+1}}, V^k_{h+1}\big\rangle, \quad T_4 = \sum_{k=1}^{K}\Big(\sum_{h=1}^{H} \hat r^k_h(s^k_h, a^k_h) - V^{\pi^k}_1(s^k_1)\Big),
$$

$$
T_5 = \sum_{k,h} \mathbb{V}\big(\hat P^k_{s,a,h}, V^k_{h+1}\big), \qquad T_6 = \sum_{k,h} \mathbb{V}\big(P_{s,a,h}, V^k_{h+1}\big).
$$

Suppose that $K \ge 2$ and $K \ge BSAH$. Then with probability at least $1 - 15SAH^2K^2\delta'$,

$$
T_2 \le 61\sqrt{2SAH(\log_2 K)\log(1/\delta')\, T_5} + 8\sqrt{SAH^3K(\log_2 K)\log(1/\delta')} + 151SAH^2(\log_2 K)\log(1/\delta'),
$$

$$
|T_3| \le \sqrt{8T_6\log(1/\delta')} + 3H\log(1/\delta'), \qquad |T_4| \le 6\sqrt{2SAH^3K(\log_2 K)\log(1/\delta')} + 55SAH^2(\log_2 K)\log(1/\delta').
$$

## Expansion

This node states a precise result. A good expansion adds a page for each pending prerequisite below and links it under the dependency sections.

- Proof prerequisite: Lemma 21 of the source, the reward-estimation bound: with probability at least $1 - 2SAHK\delta'$, $\sum_{k,h} |\hat r^k_h(s^k_h, a^k_h) - r_h(s^k_h, a^k_h)| \le 4\sqrt{2SAH^2(\log_2 K)\log(1/\delta')}\sqrt{\sum_{k,h} r_h(s^k_h, a^k_h)} + 52SAH^2(\log_2 K)\log(1/\delta')$ and $\sum_{k,h} \hat r^k_h(s^k_h, a^k_h) \le 2\sum_{k,h} r_h(s^k_h, a^k_h) + 60SAH^2(\log_2 K)\log(1/\delta')$.
- Proof prerequisite: The empirical Bernstein inequality of Maurer and Pontil (2009), Theorem 4, which the source quotes as its Lemma 19, for i.i.d. $Z, Z_1, \dots, Z_n$ in $[0, 1]$ with $n \ge 2$. The variance terms agree: the source writes $\sqrt{2\hat V_n \log(2/\delta)/(n-1)}$ with the empirical variance $\hat V_n = \frac{1}{n}\sum_i (Z_i - \bar Z)^2$, and Theorem 4 writes $\sqrt{2V_n \ln(2/\delta)/n}$ with the unbiased sample variance $V_n = \frac{1}{n(n-1)}\sum_{i<j}(Z_i - Z_j)^2$, and $\hat V_n/(n-1) = V_n/n$. The difference is that Theorem 4 bounds $\mathbb{E}Z - \frac{1}{n}\sum_i Z_i$ from above, one-sided, while Lemma 19 bounds its absolute value at the same level $\delta$. A two-sided form follows by applying Theorem 4 to $Z$ and to $1 - Z$, with probability at least $1 - 2\delta$, or at level $\delta$ with $\ln(4/\delta)$ in place of $\ln(2/\delta)$; a page should state that form and check that it gives what the source's proof uses.
- Proof prerequisite: Freedman's inequality in the form of Lemma 15 of the source, for a martingale $(M_n)$ with $M_0 = 0$ and increments bounded by $c$: $\Pr\big[|M_n| \ge 2\sqrt{2}\sqrt{\mathrm{Var}_n \log(1/\delta)} + 2\sqrt{\epsilon\log(1/\delta)} + 2c\log(1/\delta)\big] \le 2(\log_2(nc^2/\epsilon) + 1)\delta$, with $\mathrm{Var}_n$ the predictable quadratic variation; for its proof the source refers to Lemma 11 of Z. Zhang, Y. Zhou and X. Ji, "Model-free reinforcement learning: from clipped pseudo-regret to sample complexity", International Conference on Machine Learning (2021), 12653–12662, as listed in the source's references. As printed the right side is negative when $\epsilon > 2nc^2$, so a page should restrict $\epsilon$, for instance to $0 < \epsilon \le nc^2$. The graph's Freedman page is stated for processes with discrete steps, which covers the transition terms but not the reward terms, whose distributions on $[0, H]$ are arbitrary.

## Depends on

- [Modified Monotonic Value Propagation](modified-monotonic-value-propagation.md)

## Proof depends on

- [Inverse batch sizes of modified Monotonic Value Propagation sum to at most $2SAH\log_2 K$](mvp-inverse-batch-size-sum.md)
- [Freedman's maximal inequality for adaptive supermartingales](../../../../Probability/concentration-inequalities/adaptive-martingale-tail-bounds/freedman-maximal-inequality.md)

## Sources

- Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, "Settling the Sample Complexity of Online Reinforcement Learning", *Journal of the ACM* (2025), doi:10.1145/3733592, read in the accepted version arXiv:2307.13586v4, numbering of v4, Lemma 10 with the bounds (36) and its proof (Appendix C.2), the terms (34) and (35), the standing assumption (31) of Section 5, and Lemmas 15, 19, 20 and 21 (Appendix A). [arXiv](https://arxiv.org/abs/2307.13586v4)
- A. Maurer and M. Pontil, "Empirical Bernstein bounds and sample variance penalization", *Proceedings of the 22nd Conference on Learning Theory* (COLT 2009), read in arXiv:0907.3740v1, numbering of v1: Theorem 4 and the sample variance defined before it.
