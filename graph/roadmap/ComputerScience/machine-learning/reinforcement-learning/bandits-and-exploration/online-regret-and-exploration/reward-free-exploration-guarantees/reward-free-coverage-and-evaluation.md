# Coverage and uniform evaluation for reward-free exploration

The exploration analysis concerns which state-action pairs the policy mixture visits. The planning analysis concerns how accurately one set of empirical transitions evaluates all policies and rewards from the initial law $\mu$.

Write $S,A,H$ for the positive numbers of states, actions and stages, $N_0$ for the number of learning episodes per target, and $N$ for the number of fresh trajectories. Use $p\in(0,1)$ for the failure probability of each guarantee separately. Let $d_h^\pi(s,a)$ be the probability of $(s_h,a_h)=(s,a)$ under policy $\pi$ from $\mu$. Use the $\delta$-significance criterion from [Reward-free exploration](../reward-free-exploration.md), including equality at the threshold $\delta>0$ as in the display in Definition 3.2. Write $\lambda_h$ for the stage-$h$ state-action marginal of the trajectory distribution used to collect data, not the initial law.

## Depends on

- [Reward-free exploration](../reward-free-exploration.md)
- [Episodic Markov decision process with stage-dependent transitions](../episodic-mdp-with-stage-dependent-transitions.md)
- [Stochastic policy](../../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md)
- [Value of a stochastic policy in an episodic MDP](../../../offline-policy-evaluation-and-learning/stoch-value.md)
- [Suboptimality of a stochastic policy in an episodic MDP](../../../offline-policy-evaluation-and-learning/sub-opt.md)
- [Policy mixture for reward-free exploration](reward-free-policy-mixture.md)
- [Empirical planning after reward-free exploration](reward-free-empirical-planning.md)

## Proof depends on

- [Freedman's maximal inequality for adaptive supermartingales](../../../../../../Probability/concentration-inequalities/adaptive-martingale-tail-bounds/freedman-maximal-inequality.md)
- [Optimal stochastic policies of a finite episodic MDP](../../../offline-policy-evaluation-and-learning/exists-stoch-value-eq-i-sup.md)
- [Bellman optimality recursion and greedy optimal policies in a tabular episodic MDP](../optimal-value-bellman.md)

## Expansion

- Give EULER (Zanette and Brunskill, Algorithm 1) a page as an online episodic learner, and separate its guarantee for the indicator rewards (Lemma 3.4, logarithm $\log(SAHN_0/p)$) from the stationary regret bound, using the stage augmentation in Section C.1.
- State Theorem 3.3, for the policy mixture with the learner taken to be EULER, with $N_0\ge cS^2AH^4\log^3(SAH/(p\delta))/\delta$ episodes per target for an absolute constant $c$, and coverage $d_h^\pi(s,a)\le 2SAH\lambda_h(s,a)$ for every policy and action at each $\delta$-significant state and stage.
- State the finite-horizon value-difference identity of Lemma C.1 for two sets of rewards and transitions, taking the trajectory expectation under the second process and the continuation value under the first.
- Isolate Lemma C.2's Bernstein and covering bound for the weighted squared transition error at each stage, uniform over functions from states to $[0,H]$ and deterministic action choices at that stage.
- For planning tolerance $\eta>0$, separate Lemma 3.6's simultaneous evaluation error of at most $\eta$ from Theorem 3.5's policy loss of at most $3\eta$, with $\delta=\eta/(2SH^2)$ and $N\ge cH^5S^2A\log(SAH/(p\eta))/\eta^2$ independent trajectories of this MDP, each drawn by choosing a policy from a fixed law on policies and running it from $\mu$ with transitions $P_h$ at stage $h$, where the stage-$h$ state-action marginals $\lambda_h$ of this trajectory law satisfy the coverage condition, for a sufficiently large absolute constant $c$.

## Sources

- C. Jin, A. Krishnamurthy, M. Simchowitz and T. Yu, [*Reward-Free Exploration for Reinforcement Learning*](https://proceedings.mlr.press/v119/jin20d/jin20d.pdf), ICML 2020, PMLR 119, Definition 3.2, Lemma 3.4 and Theorem 3.3 in Section 3.1, Lemma 3.6 and Theorem 3.5 in Section 3.2, and Section 3.3 (value iteration and the natural policy gradient solver, Algorithm 4 and Proposition 3.7).
- Jin, Krishnamurthy, Simchowitz and Yu, [published supplement](https://proceedings.mlr.press/v119/jin20d/jin20d-supp.pdf) to the same article, Sections C.1 to C.3, including Lemmas C.1 and C.2. Lemma C.1 credits Dann, Lattimore and Brunskill (2017), Lemma E.15 (not read; unverified).
- A. Zanette and E. Brunskill, [*Tighter Problem-Dependent Regret Bounds in Reinforcement Learning without Domain Knowledge using Value Function Bounds*](https://proceedings.mlr.press/v97/zanette19a/zanette19a.pdf), ICML 2019, PMLR 97, Theorem 1 (stationary regret bound); the adaptation to the artificial rewards is in Jin et al., supplement, Section C.1.
- Jin, Krishnamurthy, Simchowitz and Yu, [*Reward-Free Exploration for Reinforcement Learning*, arXiv:2002.02794v1](https://arxiv.org/pdf/2002.02794v1), 2020, long version, Sections C.2 and C.3, pp. 21 to 24 (parallel statements and analysis, including Lemmas C.1 and C.2).
