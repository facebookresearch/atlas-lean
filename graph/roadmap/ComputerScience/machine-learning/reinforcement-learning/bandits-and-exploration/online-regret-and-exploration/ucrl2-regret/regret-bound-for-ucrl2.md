# Regret bound for UCRL2

In a communicating MDP with $S$ states, $A$ actions, diameter $D$ and rewards in $[0,1]$, the regret of UCRL2 started in any state is at most $34DS\sqrt{AT\log(T/\delta)}$ after $T$ steps, simultaneously for all $T > 1$, with probability at least $1-\delta$. Only $S$ and $A$ are given to the algorithm.

Let $M$ be an unknown MDP with $S$ states, $A$ actions, rewards drawn independently from distributions on $[0, 1]$, and finite diameter $D = D(M)$, and run UCRL2 with confidence parameter $\delta \in (0, 1)$. Then for every initial state $s$, under the law of the run of UCRL2 started in $s$, with probability at least $1 - \delta$ the regret against the optimal average reward satisfies, simultaneously for every $T > 1$,

$$
\Delta(M, \mathrm{UCRL2}, s, T) \le 34 \cdot DS\sqrt{AT\log\frac{T}{\delta}} .
$$

## Depends on

- [Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Diameter of a Markov decision process](../diameter-of-an-mdp.md)
- [UCRL2 and extended value iteration](../ucrl2-and-extended-value-iteration.md)
- [Regret against the optimal average reward](../regret-against-optimal-average-reward.md)

## Proof depends on

- [Convergence and stopping guarantee for extended value iteration](extended-value-iteration-convergence.md)
- [Number of episodes started by UCRL2](ucrl2-episode-count.md)
- [Square-root bound for increments weighted by previous totals](square-root-bound-for-weighted-increments.md)
- [Finite Jensen inequality for concave functions](../../../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/finite-jensen-inequality-for-concave-functions.md)
- [UCRL2 confidence sets contain the true MDP with high probability](../ucrl2-confidence-sets-contain-true-mdp.md)
- [Finite-step optimal values have span at most the diameter](../finite-step-value-span-at-most-diameter.md)
- [Azuma-Hoeffding inequality for adaptive processes with bounded conditional ranges](../../../../../../Probability/concentration-inequalities/adaptive-martingale-tail-bounds/azuma-hoeffding-bounded-conditional-ranges.md)

## Expansion

The bound is $\tilde O(DS\sqrt{AT})$ in the number $T$ of steps; [Regret lower bound for MDPs with a given diameter](../regret-lower-bound-for-given-diameter.md) gives a bound of order $\sqrt{DSAT}$, so a gap of $\sqrt{DS}$ remains, which the authors conjecture is on the side of the upper bound. It implies that the average regret per step is at most $\varepsilon$ after $T \ge 4 \cdot 34^2 \cdot \frac{D^2S^2A}{\varepsilon^2}\log\frac{34DSA}{\delta\varepsilon}$ steps (Corollary 3). A gap-dependent version (Theorem 4), for UCRL2 run with $\delta = 1/(3T)$ and so depending on $T$, bounds the expected regret by $34^2 D^2S^2A\log(T)/g$ plus a term independent of $T$, with $g$ the gap in average reward between the best and second-best policy. An episodic MDP with stage-dependent transitions becomes an MDP with $SH$ states by augmenting the state with the stage; Jin, Allen-Zhu, Bubeck and Jordan note that this MDP is weakly communicating with diameter at least $H$, and the augmentation alone does not make the diameter finite. When it is finite, the bound is at least $\tilde O(\sqrt{H^4S^2AT})$ in steps, larger than the episodic bounds in [Regret bound for UCBVI with Hoeffding bonuses](../ucbvi-hoeffding-regret-bound.md) and [Regret bound for Q-learning with Hoeffding bonuses](../optimistic-q-learning-hoeffding-regret-bound.md).

The proof fixes the initial state, splits the regret into episodes, and takes the union bound over the horizons $T$ at the end (Section 4.4, (23)); no event across runs from different initial states is involved. Section 4.1 bounds the reward fluctuations in (7) by Hoeffding's inequality conditioned on the final visit counts. Those counts depend on earlier rewards through the policy choices, so this conditioning does not give independent variables. The expansion instead applies [Azuma-Hoeffding inequality for adaptive processes with bounded conditional ranges](../../../../../../Probability/concentration-inequalities/adaptive-martingale-tail-bounds/azuma-hoeffding-bounded-conditional-ranges.md) to the differences $r_t-\bar r(s_t,a_t)$, each of conditional range at most $1$ given the history and the current state-action pair before the reward. Section 4.2 bounds the contribution of episodes with failed confidence sets in (9). For episodes starting at $t_k$ whose confidence set contains the true MDP, Theorem 7 with (6) supplies the optimism bound $\tilde\rho_k\ge\rho^\star-1/\sqrt{t_k}$ in (10). Here $\rho^\star$ is the true optimal average reward and $\tilde\rho_k$ is the minimum over starting states of the chosen policy's average reward in its optimistic MDP (Figure 1, step 5).

To apply [Convergence and stopping guarantee for extended value iteration](extended-value-iteration-convergence.md) in episode $k$, write the reward interval of Figure 1, the confidence interval around $\hat r_k(s,a)$ intersected with $[0,1]$, by its midpoint, which lies in $[0,1]$, and its half-width $d'(s,a)\ge 0$. Its upper endpoint is then the reward used by extended value iteration. For an unvisited pair the empirical transition vector is zero, not a probability law, but the radius in (4) is greater than $2$. So every probability law is admissible, and any probability law serves as the centre $\hat p(\cdot\mid s,a)$. This reduction only serves to apply the planning theorem; the regret argument keeps the reward range of Figure 1.

Section 4.3.1 uses (11) and (12) to bound the episode regret by a transition term plus reward and planning errors. In Section 4.3.2, the transition term splits into a model error and a term controlled by martingale differences plus at most $D$ per episode. Proposition 18 bounds the number of episodes in (18) only for $T\ge SA$; for $1<T<SA$ the theorem holds trivially, since the regret is at most $T<\sqrt{SAT}$, below the stated bound because $D\ge 1$ and $\log(T/\delta)>\log 2$. Section 4.3.3 applies Lemma 19 to the per-episode visit counts $z_k=v_k(s,a)$ for each pair, then uses Jensen's inequality to obtain (20).

Besides the proof of Theorem 7, the following steps still need separate treatment:

- Through the confidence-set lemma, the deviation bound (44) of Appendix C.1, attributed there to Weissman, Ordentlich, Seroussi, Verdú and Weinberger (2003) (not read; unverified): for the empirical law $\hat p$ of $n\ge 1$ independent draws from a law $p$ on $m$ outcomes and $\varepsilon>0$, the probability of $\lVert\hat p-p\rVert_1\ge\varepsilon$ is at most $(2^m-2)\exp(-n\varepsilon^2/2)$.
- The estimate in Section 4.3.1, (12), at an iteration $i$ satisfying (6): for every state $s$,

    $$
    \left|u_{i+1}(s)-u_i(s)-\tilde\rho_k\right|\le 1/\sqrt{t_k}.
    $$

    This compares the increment with the chosen policy's reward, not the optimal reward. Jaksch, Ortner and Auer attribute it to M. L. Puterman, *Markov Decision Processes* (1994), Theorem 8.5.6 (not read; unverified).
- The bound (9) uses that an episode starting at $t_k$ lasts at most $t_k$ steps. Under Figure 1 it lasts at most $\sum_{s,a}\max\{1,N_k(s,a)\}=t_k-1+u_k$ steps, where $u_k$ is the number of unvisited pairs. This exceeds $t_k$ when two or more pairs are unvisited, because several of them can be sampled before a stopping threshold is reached. The expansion replaces that step by one event, given by Lemma 17 through [UCRL2 confidence sets contain the true MDP with high probability](../ucrl2-confidence-sets-contain-true-mdp.md), on which the confidence sets contain the true MDP at every episode start up to $T$. It then checks that the failure probability $\delta$ covers this event together with the martingale tails for every horizon $T$.

## Sources

- T. Jaksch, R. Ortner and P. Auer, "Near-optimal Regret Bounds for Reinforcement Learning", *Journal of Machine Learning Research* 11 (2010), 1563–1600: Theorem 2, Corollary 3, Theorems 4 and 5, Figure 1 and (6), Section 4 (proof of Theorem 2, inequalities (7) to (23) and Lemma 10), Section 8 (open problems), Theorem 7 with its proof in Appendix B, Section 4.3.1, p. 1575 (estimate (12)), Appendix C.1–C.3, pp. 1592–1594 (Lemma 17, (44), Proposition 18 and Lemma 19). [PDF](https://www.jmlr.org/papers/volume11/jaksch10a/jaksch10a.pdf)
- P. Auer, T. Jaksch and R. Ortner, "Near-optimal Regret Bounds for Reinforcement Learning", *Advances in Neural Information Processing Systems 21* (NeurIPS 2008), the extended abstract of the journal paper, Theorem 2 there. [PDF](https://proceedings.neurips.cc/paper_files/paper/2008/file/e4a6222cdb5b34375400904f03d8e6a5-Paper.pdf)
- C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, "Is Q-learning Provably Efficient?", NeurIPS 2018, Table 1 and footnote 1 (UCRL2 applied to episodic MDPs). [PDF](https://proceedings.neurips.cc/paper_files/paper/2018/file/d3b1fb02964aa64e257f9f26a31f72cf-Paper.pdf)
