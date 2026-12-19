# Regret decomposition and confidence widths for posterior sampling

The [Bayesian regret bound for episodic posterior sampling](bayesian-regret-bound-for-psrl.md) uses a comparison of the selected policy's value in the posterior draw $M_k$ for episode $k$ and in the true MDP $M^*$. The prior $f$ is the law of $M^*$.

## Expansion

- State the posterior sampling identity for conditional expectations given the history at the start of the episode (Lemma 1).
- State the equality between expected cumulative regret and the expected sum of the selected policies' value differences, sampled minus true, averaged over the initial state distribution (Theorem 2, equation (4)).
- State the episodic simulation identity expressing that difference in expectation as a sum of one-step Bellman errors along the true trajectory (equation (6)).
- Give the confidence bounds for the $\ell_1$ error of empirical transition laws and the absolute error of reward means at episode starts, including pairs with no visits (§5.2).
- Bound the sum of the confidence widths clipped at one over visited state-action pairs, using counts fixed at the start of each episode (equation (8) and Appendix B).

## Depends on

- [A prior on episodic Markov decision processes](prior-on-episodic-mdps.md)
- [Posterior sampling in fixed-length episodes](episodic-posterior-sampling.md)
- [Value of a Markov policy in a tabular episodic MDP](../../online-regret-and-exploration/value.md)
- [Optimal value of a tabular episodic MDP](../../online-regret-and-exploration/optimal-value.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Conditional expectation given a σ-field](../../../../../Probability/foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Tower property of conditional expectation](../../../../../Probability/foundations/conditional-expectation/tower-property/tower-property.md)
- [Bellman equations and value bounds of a Markov policy in a tabular episodic MDP](../../online-regret-and-exploration/value-bellman.md)
- [UCRL2 confidence sets contain the true MDP with high probability](../../online-regret-and-exploration/ucrl2-confidence-sets-contain-true-mdp.md) (the concentration argument, applied at fixed episode starts)
- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)

## Sources

- I. Osband, D. Russo and B. Van Roy, [*(More) Efficient Reinforcement Learning via Posterior Sampling*](https://proceedings.neurips.cc/paper_files/paper/2013/file/6a5889bb0190d0211a991f47bb19a777-Paper.pdf), *Advances in Neural Information Processing Systems* 26 (2013), §4, pp. 4–5 (Lemma 1 and Theorem 2), §5, pp. 5–7 (Lemma 2, equations (6) to (8) and footnote 3), and Appendix B, p. 10 (width sum).
- T. Jaksch, R. Ortner and P. Auer, [*Near-optimal Regret Bounds for Reinforcement Learning*](https://www.jmlr.org/papers/volume11/jaksch10a/jaksch10a.pdf), *Journal of Machine Learning Research* 11 (2010), Appendix C.1, Lemma 17, pp. 1592–1593 (confidence argument cited in §5.2 of the PSRL paper).
