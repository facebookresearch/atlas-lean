# Lower bound for reward-free exploration

When $A \ge 2$, $S \ge C\log_2 A$, $H \ge C\log_2 S$ and $0 < \varepsilon \le \min\{1/4, H/48\}$, with $C$ universal, any reward-free exploration algorithm that returns $\varepsilon$-optimal policies for all reward functions with probability at least $1/2$ needs $\Omega(S^2AH^2/\varepsilon^2)$ exploration episodes in expectation on some episodic MDP, even with randomized history-dependent returned policies.

There is a universal constant $C > 0$ such that the following holds. Let $A \ge 2$, $S \ge C\log_2 A$, $H \ge C\log_2 S$ and $0 < \varepsilon \le \min\{1/4, H/48\}$. Every algorithm for [reward-free exploration](reward-free-exploration.md) that meets its success criterion with failure probability $p = 1/2$ and accuracy $\varepsilon$, that is, returns $\varepsilon$-optimal policies for an arbitrary number of reward functions with values in $[0, 1]$, collects, on some MDP depending on the algorithm and on $\varepsilon$, in expectation

$$
\Omega\Big(\frac{S^2 A H^2}{\varepsilon^2}\Big)
$$

exploration episodes, the MDP being an [episodic MDP](episodic-mdp-with-stage-dependent-transitions.md) with $S$ states, $A$ actions and horizon $H$. This remains true if the algorithm may return randomized or history-dependent policies, and if the rewards and transitions of the MDPs considered are identical across stages.

## Depends on

- [Reward-free exploration](reward-free-exploration.md)
- [Episodic Markov decision process with stage-dependent transitions](episodic-mdp-with-stage-dependent-transitions.md)
- [History-dependent randomized policies and trajectory laws](../../../../heuristic-search-and-planning/markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md)

## Proof depends on


- [Fano's method: lower bound on the error of multiple hypothesis testing](../../../../../Probability/statistical-estimation/minimax-lower-bounds/fano-and-two-point-minimax-rates/fano-multiple-testing-lower-bound.md)
- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)
- [Single-state hard family for reward-free exploration](../../markov-decision-processes/reward-free-single-state-instance.md)
- [Binary-tree embedding for reward-free exploration](../../markov-decision-processes/reward-free-binary-tree-embedding.md)

## Expansion

The lower bound matches the $S^2A/\varepsilon^2$ dependence of the [reward-free upper bound](reward-free-exploration-upper-bound.md) up to logarithmic factors and lower-order terms. Its $H^2$ factor leaves a gap of $H^3$ against the leading upper-bound term. In the [single-state hard family](../../markov-decision-processes/reward-free-single-state-instance.md), only the transitions out of the initial state are unknown. One factor of $S$ comes from having to distinguish distributions over $\Theta(S)$ possible successors, rather than from having to learn transitions out of $\Theta(S)$ different states. The theorem allows an unlimited number of reward queries; the paper leaves open whether the same lower bound holds for a small family fixed in advance.

For the single-instance lower bound (Lemma 4.2 and its formal version, Lemma D.2 of arXiv:2002.02794v1), the remaining steps are to construct a packing of $\exp(\Omega(n))$ transition vectors (Lemma D.6), prove the concentration estimate for agreements of balanced sign vectors via comparison with $W\sim\mathrm{Binomial}(n,1/2)$ (Lemma D.9), and use the two-sided Hoeffding bound $\Pr(|W/n-1/2|\ge\gamma/2)\le 2e^{-2(\gamma/2)^2n}$ and a union bound over pairs to control the inner products. Correctness on exponentially many reward queries must then be shown to decode the packing member for each action (Lemmas D.8 and D.11). The estimation lower bound (Lemma D.7) must give the requisite $\Omega(nA/\varepsilon^2)$ expected episodes for $n\ge c_0\log_2 A$, with a universal constant $c_0$.

Two information-theoretic prerequisites still need exact statements. The stopped-transcript KL identity uses a Wald argument to write the divergence as the expected number of plays of the changed action under the first law times its one-step divergence; the fixed-horizon bandit decomposition does not cover this stopping rule. The comparison-law version of Fano (Lemma D.10) must cover countably many possible transcripts, not just a finite observation set. For $M\ge 2$ hypotheses with transcript laws $P_1,\ldots,P_M$, it bounds the average decoding error below by $1-(\log 2+M^{-1}\sum_{j=1}^M \mathrm{KL}(P_j\Vert P_0))/\log M$ for any comparison law $P_0$, with natural logarithms and KL denoting Kullback–Leibler divergence.

The [binary-tree embedding](../../markov-decision-processes/reward-free-binary-tree-embedding.md) specifies the shared absorbing states and the reward that singles out one tree leaf. The remaining proof must show that a near-optimal policy reaches that leaf with probability at least $1/2$ (Lemma D.3) and that its conditional action there solves the corresponding single-instance planning problem to the required accuracy (Lemma D.4). The proof of Theorem 4.1 in Section D.3 must then show that the learner pays the single-instance cost at all $n=\Omega(S)$ leaves, yielding the $\Omega(S^2A/\varepsilon^2)$ bound before horizon amplification, and that collecting the absorbing-state reward for $\Omega(H)$ stages yields the extra $H^2$ factor.

## Sources

- C. Jin, A. Krishnamurthy, M. Simchowitz and T. Yu, "Reward-Free Exploration for Reinforcement Learning", *Proceedings of the 37th International Conference on Machine Learning* (ICML 2020), PMLR 119: Theorem 4.1 and the remarks after it, Lemma 4.2 and its proof sketch, the embedding into a binary tree in Section 4, and the appendix proof of the lower bound (the single-state lemma, the embedding correspondence and Fano's inequality). [PDF](https://proceedings.mlr.press/v119/jin20d/jin20d.pdf)
- The same paper, arXiv:2002.02794v1 (2020), whose appendix numbering the expansion plan uses: Lemmas D.2 to D.11 and Section D.3. [arXiv](https://arxiv.org/abs/2002.02794v1)
