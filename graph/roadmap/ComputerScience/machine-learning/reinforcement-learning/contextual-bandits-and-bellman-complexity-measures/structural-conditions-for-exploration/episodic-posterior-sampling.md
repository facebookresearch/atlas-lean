# Posterior sampling in fixed-length episodes

Posterior sampling for reinforcement learning (PSRL), denoted by $\pi^{\mathrm{PS}}_\tau$, uses a prior $f$ on episodic MDPs of horizon $\tau$. Episode $k\ge 1$ starts at time $t_k=(k-1)\tau+1$. Use the full transition history $H_{t_k}$: for each $1\le t<t_k$ retain the state, action, reward and observed successor $(s_t,a_t,r_t,y_t)$.

1. Before the reset, sample $M_k$ from a regular conditional distribution $f(\cdot\mid H_{t_k})$ of $M^*$ given this history. Use fresh randomness, so that $M_k$ and $M^*$ are conditionally independent given $H_{t_k}$. The first draw uses $f$. Use a measurable version of the kernel on the standard Borel space of MDPs; its values on a null set of histories may be chosen arbitrarily subject to measurability.
2. Take $\mu_k=\mu^{M_k}$ using the fixed measurable tie rule. Draw $s_{t_k}$ afresh from the common initial distribution $\rho$.
3. For $i=1,\ldots,\tau$ set $t=t_k+i-1$, take $a_t=\mu_k(s_t,i)$ and record the reward and successor from the true MDP. If $i<\tau$, set $s_{t+1}=y_t$. Retain the terminal successor too, but never count the next episode's reset as a transition.

## Depends on

- [A prior on episodic Markov decision processes](prior-on-episodic-mdps.md)
- [Episodic Markov decision process with stage-dependent transitions](../../online-regret-and-exploration/episodic-mdp-with-stage-dependent-transitions.md)
- [Optimal value of a tabular episodic MDP](../../online-regret-and-exploration/optimal-value.md)
- [Optimal Markov policies exist in a tabular episodic MDP](../../online-regret-and-exploration/exists-value-eq-optimal-value.md)
- [Regular conditional distribution (kernel form)](../../../../../Probability/foundations/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Existence of regular conditional distributions (kernel form)](../../../../../Probability/foundations/regular-conditional-distributions/exists-regular-conditional-distribution.md)
- [Measurable choice of a minimiser](../../../../../Probability/statistical-estimation/minimax-lower-bounds/exists-measurable-argmin.md)

## Proof depends on

None.

## Sources

- I. Osband, D. Russo and B. Van Roy, [*(More) Efficient Reinforcement Learning via Posterior Sampling*](https://proceedings.neurips.cc/paper_files/paper/2013/file/6a5889bb0190d0211a991f47bb19a777-Paper.pdf), *Advances in Neural Information Processing Systems* 26 (2013), §2, p. 3 (policy and history written as triples) and §3, p. 3 (PSRL pseudocode, including the successor observation at every stage).
- I. Osband and B. Van Roy, [*Why is Posterior Sampling Better than Optimism for Reinforcement Learning?*](https://proceedings.mlr.press/v70/osband17a/osband17a.pdf), ICML 2017, PMLR 70, §2 and Algorithm 2, lines 1–7, PDF pp. 2–3 (the explicit four-entry history update used here).
- D. P. Bertsekas and S. E. Shreve, [*Stochastic Optimal Control: The Discrete Time Case*](https://web.mit.edu/dimitrib/www/SOC_1978.pdf), Academic Press (1978), §7.4.3, Proposition 7.27, p. 135 (conditional kernel).
