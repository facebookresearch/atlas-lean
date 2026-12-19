# Regret decomposition and confidence widths for posterior sampling

The [Bayesian regret bound for episodic posterior sampling](bayesian-regret-bound-for-psrl.md) uses a comparison of the selected policy's value in the posterior draw $M_k$ for episode $k$ and in the true MDP $M^*$. The prior $f$ is the law of $M^*$.

For $T\ge 1$ time steps and episode length $\tau$, write $m=\lceil T/\tau\rceil$ and $U=m\tau$. For $S$ states and $A$ actions, let $N_k(s,a)$ count visits to $(s,a)$ before $t_k=(k-1)\tau+1$. The common radius in §5.2 for the transition and mean reward estimates is

$$
\beta_k(s,a)=\sqrt{\frac{14S\log(2SAmt_k)}{\max\{1,N_k(s,a)\}}}.
$$

## Expansion

- State the posterior sampling identity conditional on the full history $H_{t_k}$ before the draw, including its application to the history-dependent confidence set (Lemma 1 and §5.2).
- State the equality between expected cumulative regret and the expected sum of the selected policies' value differences, sampled minus true, averaged over the initial state distribution (Theorem 2, equation (4)).
- Give the episodic simulation identity for the sum of one-step Bellman errors on the true trajectory, retaining $H_{t_k}$ alongside $M^*$ and $M_k$ when restricting to the confidence event (§5.1).
- For each pair, apply the empirical $\ell_1$ and reward mean bounds to fixed positive prefixes of its independent observations given $M^*$, then take a union bound over pairs and possible counts $1,\ldots,t_k-1$, without conditioning on the visit count (§5.2).
- Leave both laws unrestricted at count zero and charge the full clipped width there.
- Account for both MDPs' radii before clipping the one-step error at $\tau$: check the width $\tau\min\{2\beta_k(s,a),1\}$ rather than assuming a single radius suffices in (8).
- Sum over all $U$ stages with counts frozen at episode starts and cap the cumulative regret at $U$, not $T$, in the Appendix B estimate.
- Treat $T<\tau$ with the one-episode cap $\tau$ and handle $S=A=1$ separately by the unique policy.

## Depends on

- [A prior on episodic Markov decision processes](prior-on-episodic-mdps.md)
- [Posterior sampling in fixed-length episodes](episodic-posterior-sampling.md)
- [Value of a Markov policy in a tabular episodic MDP](../../online-regret-and-exploration/value.md)
- [Optimal value of a tabular episodic MDP](../../online-regret-and-exploration/optimal-value.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Conditional expectation given a σ-field](../../../../../Probability/foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [L¹ distance from the empirical frequencies of a sample to a vector](../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/empirical-l1-dist.md)

## Proof depends on

- [Tower property of conditional expectation](../../../../../Probability/foundations/conditional-expectation/tower-property/tower-property.md)
- [Bellman equations and value bounds of a Markov policy in a tabular episodic MDP](../../online-regret-and-exploration/value-bellman.md)
- [L¹ deviation inequality for the empirical distribution](../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-le-empirical-l1-dist-le.md)
- [Countable subadditivity of a measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)

## Sources

- I. Osband, D. Russo and B. Van Roy, [*(More) Efficient Reinforcement Learning via Posterior Sampling*](https://proceedings.neurips.cc/paper_files/paper/2013/file/6a5889bb0190d0211a991f47bb19a777-Paper.pdf), *Advances in Neural Information Processing Systems* 26 (2013), §2, p. 3 (number of episodes), §4, pp. 4–5 (Lemma 1 and Theorem 2), §5, pp. 5–7 (Lemma 2, equations (6) to (8) and footnote 3), and Appendix B, p. 10 (width sum). The expansion asks for the history, two radii and full episodes to be tracked explicitly; equation (8) prints a single radius and Appendix B uses $T$ for the sum over whole episodes.
- T. Jaksch, R. Ortner and P. Auer, [*Near-optimal Regret Bounds for Reinforcement Learning*](https://www.jmlr.org/papers/volume11/jaksch10a/jaksch10a.pdf), *Journal of Machine Learning Research* 11 (2010), Appendix C.1, Lemma 17, pp. 1592–1593 (confidence argument cited in §5.2 of the PSRL paper).
