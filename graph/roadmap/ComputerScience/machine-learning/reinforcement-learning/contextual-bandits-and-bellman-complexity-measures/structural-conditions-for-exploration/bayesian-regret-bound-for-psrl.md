# Bayesian regret bound for episodic posterior sampling

Let $M^*$ have any prior law $f$ on episodic Markov decision processes with $S\ge 1$ states, $A\ge 1$ actions and a fixed integer episode length $\tau\ge 1$. The transition and reward laws for each state-action pair are the same at every stage, with rewards in $[0,1]$.

Run posterior sampling for reinforcement learning (PSRL), $\pi^{\mathrm{PS}}_\tau$, with this same $f$. Write $\rho$ for the initial state distribution, $\mu^*=\mu^{M^*}$ for an optimal policy in $M^*$ and $\mu_k$ for the policy chosen for episode $k$.

For an integer $T\ge 1$ counting time steps, the regret charges the full value gap for each episode started by time $T$, even if the last episode is incomplete:

$$
\operatorname{Regret}(T,\pi^{\mathrm{PS}}_\tau)
=\sum_{k=1}^{\lceil T/\tau\rceil}\sum_{s\in\mathcal S}\rho(s)
\left(V^{M^*}_{\mu^*,1}(s)-V^{M^*}_{\mu_k,1}(s)\right).
$$

Here $\mathcal S$ is the state set and both values are taken from stage one in the true MDP. The Bayesian regret satisfies

$$
\mathbb E\big[\operatorname{Regret}(T,\pi^{\mathrm{PS}}_\tau)\big]
=O\!\left(\tau S\sqrt{A T\log(S A T)}\right).
$$

This is a finite-time bound: the constant in $O$ is the same for every prior $f$ and does not depend on $S$, $A$, $\tau$ or $T$. The expectation includes the draw of $M^*$, the random observations in the episodes and the sampling by PSRL; it is not a bound conditional on a particular $M^*$.

## Depends on

- [A prior on episodic Markov decision processes](prior-on-episodic-mdps.md)
- [Posterior sampling in fixed-length episodes](episodic-posterior-sampling.md)
- [Stationary episodic Markov decision process](../../online-regret-and-exploration/is-stationary.md)
- [Value of a Markov policy in a tabular episodic MDP](../../online-regret-and-exploration/value.md)
- [Optimal value of a tabular episodic MDP](../../online-regret-and-exploration/optimal-value.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Regret decomposition and confidence widths for posterior sampling](posterior-sampling-regret-analysis.md)

## Sources

- I. Osband, D. Russo and B. Van Roy, [*(More) Efficient Reinforcement Learning via Posterior Sampling*](https://proceedings.neurips.cc/paper_files/paper/2013/file/6a5889bb0190d0211a991f47bb19a777-Paper.pdf), *Advances in Neural Information Processing Systems* 26 (2013), §1, p. 2 (finite-time bounds), §2, p. 3 (regret), §3.1, Theorem 1, equation (1) and the following paragraph, p. 4 (Bayesian bound), §7, p. 8 (independence of the prior), and Appendix B, p. 10 (explicit form of the bound).
- I. Osband, D. Russo and B. Van Roy, [*(More) Efficient Reinforcement Learning via Posterior Sampling*](https://arxiv.org/pdf/1306.0940v5), arXiv:1306.0940v5 (2013), the authors' preprint version, §3.1, Theorem 1, equation (1), p. 4 (same bound as the published version).
