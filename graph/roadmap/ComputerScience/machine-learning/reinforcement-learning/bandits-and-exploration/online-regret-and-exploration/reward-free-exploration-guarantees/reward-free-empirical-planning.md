# Empirical planning after reward-free exploration

Let $\mathcal D$ consist of $N \ge 1$ trajectories in a tabular episodic MDP with nonempty finite sets of states $\mathcal S$ and actions $\mathcal A$, initial law $\mu$ and horizon $H \ge 1$. For $1 \le h \le H$, let $N_h(s,a,y)$ count trajectories with $(s_h,a_h,s_{h+1})=(s,a,y)$, and put $N_h(s,a)=\sum_{y\in\mathcal S}N_h(s,a,y)$. The empirical transition kernel $\widehat P$ has rows

$$
\widehat P_h(y\mid s,a)=\frac{N_h(s,a,y)}{N_h(s,a)}
\qquad\text{when } N_h(s,a)>0.
$$

For a pair with $N_h(s,a)=0$ the formula gives no row. The planner then takes as part of its input a probability vector $q_h(\cdot\mid s,a)$ on $\mathcal S$, fixed before any reward is supplied, and sets $\widehat P_h(\cdot\mid s,a)=q_h(\cdot\mid s,a)$; Algorithm 3 does not specify this case. Every row of $\widehat P$ is then a probability vector.

For a supplied reward $r=(r_h)_{h=1}^H$ with $r_h:\mathcal S\times\mathcal A\to[0,1]$ and tolerance $\eta>0$, the planner calls a solver on $(\widehat P,r,\eta)$ without further interaction. Its output is the solver's policy $\widehat\pi$, required to satisfy

$$
\mathbb E_{s\sim\mu}\big[\widehat V_1^\star(s;r)-\widehat V_1^{\widehat\pi}(s;r)\big]\le\eta.
$$

Here $\widehat V_1^\pi$ is the expected total reward from the given state under $\widehat P$ and the stochastic Markov policy $\pi$, and $\widehat V_1^\star$ is its pointwise supremum over such policies.

## Depends on

- [Reward-free exploration](../reward-free-exploration.md)
- [Episodic Markov decision process with stage-dependent transitions](../episodic-mdp-with-stage-dependent-transitions.md)
- [Stochastic policy](../../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md)
- [Value of a stochastic policy in an episodic MDP](../../../offline-policy-evaluation-and-learning/stoch-value.md)
- [Suboptimality of a stochastic policy in an episodic MDP](../../../offline-policy-evaluation-and-learning/sub-opt.md)

## Proof depends on

None.

## Sources

- C. Jin, A. Krishnamurthy, M. Simchowitz and T. Yu, [*Reward-Free Exploration for Reinforcement Learning*](https://proceedings.mlr.press/v119/jin20d/jin20d.pdf), ICML 2020, PMLR 119, Section 2 (policy values and accuracy) and Section 3.2, Algorithm 3 and the optimization error in the proof of Theorem 3.5 (counts and solver contract).
