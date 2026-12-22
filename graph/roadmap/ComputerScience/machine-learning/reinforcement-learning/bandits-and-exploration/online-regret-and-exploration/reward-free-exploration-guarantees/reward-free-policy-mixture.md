# Policy mixture for reward-free exploration

Consider a tabular episodic MDP with nonempty finite state and action sets $\mathcal S$ and $\mathcal A$ of sizes $S$ and $A$, horizon $H \ge 1$, initial law $\mu$ and stage-dependent transitions $P_h$. Fix positive integers $N_0$ and $N$ and an online episodic learner $L$ for this MDP, to which the state set, the action set and $H$ are known.

For each target state $s$ and stage $h \in \{1,\ldots,H\}$, run $L$ afresh for $N_0$ episodes. No reward is observed; instead $L$ is given, from the observed state and stage, the artificial reward

$$
r^{s,h}_j(x,a) = \mathbf{1}\{x=s,\ j=h\}
$$

at stage $j$ in state $x$ for every action $a$. Write $\pi^{s,h,k}$ for the policy $L$ plays in episode $k$ of this run. In each of these policies replace the action distribution at state $s$ in stage $h$ by the uniform distribution on $\mathcal A$, leaving all other choices unchanged. Algorithm 2 of Jin, Krishnamurthy, Simchowitz and Yu takes $L$ to be EULER of Zanette and Brunskill, run with the stage included in the state.

The exploration mixture draws one of the modified policies uniformly by its index $(s,h,k)$, with weight $1/(SHN_0)$ per index, and uses it throughout an episode. The data for planning consist of $N$ fresh trajectories $(s_1,a_1,\ldots,s_H,a_H,s_{H+1})$ drawn independently from this mixture conditional on the learned policies. Each starts from $\mu$ and uses $P_j$ at stage $j$.

## Depends on

- [Reward-free exploration](../reward-free-exploration.md)
- [Episodic Markov decision process with stage-dependent transitions](../episodic-mdp-with-stage-dependent-transitions.md)
- [Stochastic policy](../../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md)
- [Online episodic learning and regret](../online-episodic-learning-and-regret.md)
- [Uniform distribution on a finite type](../../../../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md)

## Proof depends on

None.

## Sources

- C. Jin, A. Krishnamurthy, M. Simchowitz and T. Yu, [*Reward-Free Exploration for Reinforcement Learning*](https://proceedings.mlr.press/v119/jin20d/jin20d.pdf), ICML 2020, PMLR 119, Section 2, Protocol 1 and Section 3.1, Algorithm 2, Lemma 3.4 and footnote 2 (artificial rewards, policy modification and sampling).
- Jin, Krishnamurthy, Simchowitz and Yu, [published supplement](https://proceedings.mlr.press/v119/jin20d/jin20d-supp.pdf) to the same article, Section C.1, final display of the proof of Theorem 3.3 (weight per policy index).
- A. Zanette and E. Brunskill, [*Tighter Problem-Dependent Regret Bounds in Reinforcement Learning without Domain Knowledge using Value Function Bounds*](https://proceedings.mlr.press/v97/zanette19a/zanette19a.pdf), ICML 2019, PMLR 97, Section 3 and Algorithm 1 (the stationary EULER subroutine).
