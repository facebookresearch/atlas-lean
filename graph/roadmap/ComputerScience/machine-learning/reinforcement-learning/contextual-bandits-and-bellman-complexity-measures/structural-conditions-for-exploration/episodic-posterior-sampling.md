# Posterior sampling in fixed-length episodes

Posterior sampling for reinforcement learning (PSRL), denoted by $\pi^{\mathrm{PS}}_\tau$, uses a prior $f$ on episodic MDPs of horizon $\tau$. Episode $k\ge 1$ starts at time $t_k=(k-1)\tau+1$. Its history $H_{t_k}$ consists of the triples of state, action and observed reward $(s_t,a_t,r_t)$ for $1\le t<t_k$.

1. Draw one MDP $M_k$ using fresh randomness from $f(\cdot\mid H_{t_k})$, the conditional law of the true MDP given this history under the prior. The first draw uses $f$ itself.
2. Choose $\mu_k=\mu^{M_k}$, the designated optimal policy for $M_k$.
3. Keep that policy for all $\tau$ stages. At stage $i=1,\ldots,\tau$, take $a_t=\mu_k(s_t,i)$ at time $t=t_k+i-1$ in the true MDP and observe the reward and next state.

## Depends on

- [A prior on episodic Markov decision processes](prior-on-episodic-mdps.md)
- [Episodic Markov decision process with stage-dependent transitions](../../online-regret-and-exploration/episodic-mdp-with-stage-dependent-transitions.md)
- [Optimal value of a tabular episodic MDP](../../online-regret-and-exploration/optimal-value.md)
- [Optimal Markov policies exist in a tabular episodic MDP](../../online-regret-and-exploration/exists-value-eq-optimal-value.md)
- [Regular conditional distribution (kernel form)](../../../../../Probability/foundations/regular-conditional-distributions/is-regular-conditional-distribution.md)

## Proof depends on

None.

## Sources

- I. Osband, D. Russo and B. Van Roy, [*(More) Efficient Reinforcement Learning via Posterior Sampling*](https://proceedings.neurips.cc/paper_files/paper/2013/file/6a5889bb0190d0211a991f47bb19a777-Paper.pdf), *Advances in Neural Information Processing Systems* 26 (2013), §2, p. 3 (history and optimal policy) and §3, p. 3 (PSRL algorithm).
