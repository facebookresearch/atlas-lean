# Regret of modified Monotonic Value Propagation without burn-in

For episodic MDPs with stage-dependent transitions and total reward per episode in $[0, H]$, modified Monotonic Value Propagation run for $K$ episodes, $K \ge 2$ a power of $2$, has regret at most of order $\min\{\sqrt{SAH^3K\log^5(SAHK/\delta)},\ HK\}$ with probability at least $1-\delta$, with no burn-in period.

There is a universal constant $C$ such that the following holds. Fix integers $S, A, H \ge 1$, a number of episodes $K \ge 2$ that is a power of $2$, and $\delta \in (0, 1)$. Run [modified Monotonic Value Propagation](modified-monotonic-value-propagation.md) with these inputs on any MDP of its environment: $S$ states, $A$ actions, horizon $H$, stage-dependent transition kernels, random immediate rewards with total reward per trajectory in $[0, H]$, and initial states drawn independently from a fixed distribution $\mu$. Per-step rewards in $[0, 1]$, such as the deterministic rewards of the linked [episodic MDP](episodic-mdp-with-stage-dependent-transitions.md) page, are a special case of this environment.

For a deterministic Markov policy $\pi$, the value under the random rewards is $V_h^\pi(s) = \mathbb{E}_\pi\big[\sum_{j=h}^H r_j' \mid s_h = s\big]$, the expectation over the rewards and the transitions when the process is started at step $h$ in $s$, and $V_h^\star(s) = \max_\pi V_h^\pi(s)$. The regret is the [episodic regret](online-episodic-learning-and-regret.md) for these values, $\mathrm{Regret}(K) = \sum_{k=1}^K (V_1^\star(s_1^k) - V_1^{\pi^k}(s_1^k))$, where $\pi^k$ is the policy the algorithm plays in episode $k$. Then with probability at least $1 - \delta$

$$
\mathrm{Regret}(K) \le C \min\Big\{\sqrt{SAH^3K \log^5\frac{SAHK}{\delta}},\ HK\Big\}.
$$

## Depends on

- [Modified Monotonic Value Propagation](modified-monotonic-value-propagation.md)
- [Online episodic learning and regret](online-episodic-learning-and-regret.md)
- [Episodic Markov decision process with stage-dependent transitions](episodic-mdp-with-stage-dependent-transitions.md)

## Proof depends on

- [Optimism of modified Monotonic Value Propagation](mvp-optimism.md)
- [Value decomposition along an episode of modified Monotonic Value Propagation](mvp-value-decomposition.md)
- [Concentration of the batch-wise empirical kernels of modified Monotonic Value Propagation](mvp-batch-kernel-concentration.md)
- [Bounds on the bonus, transition and reward terms of modified Monotonic Value Propagation](mvp-bonus-transition-reward-bounds.md)
- [Bounds on the aggregate variances of modified Monotonic Value Propagation](mvp-aggregate-variance-bounds.md)

## Proof outline

If $K \le BSAH$ with $B = 4000 (\log_2 K)^3 \log(3SAH) \log(1/\delta')$ and $\delta' = \delta/(200SAH^2K^2)$, the bound $\mathrm{Regret}(K) \le HK$ suffices. Otherwise, optimism bounds the regret by $\sum_k (V_1^k(s_1^k) - V_1^{\pi^k}(s_1^k))$, and the value decomposition splits this into four sums $T_1, \dots, T_4$: the empirical-kernel error, the bonuses, a martingale term and the reward-estimation error. The concentration of the batch-wise kernels bounds $T_1$, and the bounds on the bonus, transition and reward terms bound $T_2$, $T_3$ and $T_4$, in terms of the aggregate variances $T_5$ and $T_6$. The bounds on these aggregate variances close the system of inequalities by the inequality $\sqrt{bc} \le \epsilon b + c/(2\epsilon)$, giving $T_5 + T_6 \lesssim KH^2$ and then each $T_i \lesssim \sqrt{BSAH^3K}$.

## Background

- [Minimax regret lower bound for episodic MDPs with stage-dependent transitions](episodic-regret-lower-bound/minimax-regret-lower-bound-with-stage-dependent-transitions.md): for per-step rewards in $[0, 1]$, a worst-case expected lower bound of order $\sqrt{SAH^3K}$ for $K \ge HSA$, under that page's assumptions on the sizes $S$ and $A$, the tree and its depth (for $A = 1$ the regret is zero). The bound above matches it up to logarithmic factors.
- [Regret bound for UCBVI with Bernstein bonuses](ucbvi-bernstein-regret-bound.md): an earlier asymptotically optimal bound, which reaches the order $\sqrt{SAH^3K}$ only after a number of episodes polynomial in $S$, $A$ and $H$.

## Remarks

The source's claims beyond the statement above. The source states Theorem 1 for every $K \ge 1$ and takes $K$ to be a power of $2$ without loss of generality (Section 1, notation). From the regret bound it derives that $\tilde O(SAH^3/\varepsilon^2)$ episodes ((9)), that is $\tilde O(SAH^4/\varepsilon^2)$ sampled transitions, suffice to return an $\varepsilon$-suboptimal policy with high probability, for every $\varepsilon \in (0, H]$ (after Theorem 1).

## Sources

- Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, "Settling the Sample Complexity of Online Reinforcement Learning", *Journal of the ACM* (2025), doi:10.1145/3733592, read in the accepted version arXiv:2307.13586v4, numbering of v4: Theorem 1 with the bound (8), Section 2 with Assumption 1, the remark after it on per-step rewards in $[0, 1]$, and the regret (17), and Section 5 (the proof of Theorem 1, with (30), (31), (33), (34) and (40)–(42)). Extended abstract in *Proceedings of the 37th Annual Conference on Learning Theory* (COLT 2024), PMLR 247. [arXiv](https://arxiv.org/abs/2307.13586v4)
