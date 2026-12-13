# Optimism of modified Monotonic Value Propagation

Run [modified Monotonic Value Propagation](modified-monotonic-value-propagation.md) with inputs $S$, $A$, $H$, $K$ and $\delta$ on an MDP of its environment, with $\delta' = \delta/(200SAH^2K^2)$, and let $Q^k_h$ and $V^k_h$ be its estimates before episode $k$. For a deterministic Markov policy $\pi$ let $Q_h^\pi(s, a) = \mathbb{E}_\pi\big[\sum_{j=h}^H r_j' \mid (s_h, a_h) = (s, a)\big]$ and $V_h^\pi(s) = \mathbb{E}_\pi\big[\sum_{j=h}^H r_j' \mid s_h = s\big]$, under the random rewards and the transitions, and let $Q^\star_h(s, a) = \max_\pi Q^\pi_h(s, a)$ and $V^\star_h(s) = \max_\pi V^\pi_h(s)$. Then with probability at least $1 - 4SAHK\delta'$,

$$
Q^k_h(s, a) \ge Q^\star_h(s, a) \quad\text{and}\quad V^k_h(s) \ge V^\star_h(s) \qquad\text{for all } (s, a, h, k).
$$

## Expansion

This node states a precise result. A good expansion adds a page for each pending prerequisite below and links it under the dependency sections.

- Proof prerequisite: the monotonicity (63) of the source: for a probability vector $p$ on the states, an integer $n \ge 1$ and vectors $v$ with $0 \le v \le H$ entrywise, $f(p, v, n) = \langle p, v\rangle + \max\{\frac{20}{3}\sqrt{\mathbb{V}(p, v)\log(1/\delta')/n},\ \frac{400}{9} H\log(1/\delta')/n\}$ is non-decreasing in each entry of $v$.
- Proof prerequisite: The empirical Bernstein inequality of Maurer and Pontil (2009), Theorem 4, which the source quotes as its Lemma 19, for i.i.d. $Z, Z_1, \dots, Z_n$ in $[0, 1]$ with $n \ge 2$. The variance terms agree: the source writes $\sqrt{2\hat V_n \log(2/\delta)/(n-1)}$ with the empirical variance $\hat V_n = \frac{1}{n}\sum_i (Z_i - \bar Z)^2$, and Theorem 4 writes $\sqrt{2V_n \ln(2/\delta)/n}$ with the unbiased sample variance $V_n = \frac{1}{n(n-1)}\sum_{i<j}(Z_i - Z_j)^2$, and $\hat V_n/(n-1) = V_n/n$. The difference is that Theorem 4 bounds $\mathbb{E}Z - \frac{1}{n}\sum_i Z_i$ from above, one-sided, while Lemma 19 bounds its absolute value at the same level $\delta$. A two-sided form follows by applying Theorem 4 to $Z$ and to $1 - Z$, with probability at least $1 - 2\delta$, or at level $\delta$ with $\ln(4/\delta)$ in place of $\ln(2/\delta)$; a page should state that form and check that it gives what the source's proof uses.

## Depends on

- [Modified Monotonic Value Propagation](modified-monotonic-value-propagation.md)
- [Episodic Markov decision process with stage-dependent transitions](episodic-mdp-with-stage-dependent-transitions.md)

## Proof depends on

None.

## Sources

- Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, "Settling the Sample Complexity of Online Reinforcement Learning", *Journal of the ACM* (2025), doi:10.1145/3733592, read in the accepted version arXiv:2307.13586v4, numbering of v4, Lemma 8 and its proof (Appendix C.1, with the claim (63)), the values (14) and (15), and Lemma 19 (Appendix A). [arXiv](https://arxiv.org/abs/2307.13586v4)
- A. Maurer and M. Pontil, "Empirical Bernstein bounds and sample variance penalization", *Proceedings of the 22nd Conference on Learning Theory* (COLT 2009), read in arXiv:0907.3740v1, numbering of v1: Theorem 4 and the sample variance defined before it.
