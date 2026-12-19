# A prior on episodic Markov decision processes

Fix known finite nonempty sets of states $\mathcal S$ and actions $\mathcal A$ of sizes $S$ and $A$, a known integer episode length $\tau\ge 1$ and a common initial distribution $\rho$ on $\mathcal S$. At the start of each episode, draw the initial state afresh from $\rho$, independently of the MDP, the past and the policy draw for that episode.

For each state-action pair $(s,a)$, an MDP $M$ specifies a reward law $R^M_a(s)$ on $[0,1]$ and a transition law $P^M_a(\cdot\mid s)$ on $\mathcal S$. Use the independent reward convention: given $M$, the past, current state $s$ and action $a$, the reward $r$ and successor $y$ have joint law

$$
R^M_a(s)\otimes P^M_a(\cdot\mid s).
$$

These laws do not depend on the stage. The prior $f$ is any probability measure on the nonempty standard Borel space of such arrays of laws. Use the product of the Borel $\sigma$-algebras for weak convergence of probability measures, with $\mathcal S$ discrete. Draw the true MDP $M^*$ once from $f$ for all episodes. The product convention for one observation imposes no independence on the coordinates of $f$.

A deterministic Markov policy $\mu$ takes action $\mu(s,i)\in\mathcal A$ in state $s$ at stage $i\in\{1,\ldots,\tau\}$. Its value $V^M_{\mu,i}(s)$ is the expected sum from stage $i$ through $\tau$ of the **mean** rewards, starting in $s$ and following $\mu$ with transitions $P^M$. Thus the stationary episodic MDP used for values has the means of $R^M_a(s)$ as its reward function; the observed rewards themselves can be random. Stage $i$ corresponds to index $i-1$ in the zero-based value convention.

Fix a measurable tie rule $M\mapsto\mu^M$ selecting a policy attaining the optimal value at every state and stage. For example, order the finitely many deterministic Markov policies once and take the first such policy.

## Depends on

- [The Borel σ-algebra of the space of probability measures](../../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/borel-sigma-algebra-of-the-space-of-probability-measures.md)
- [Probability measures on a Polish space form a Polish space](../../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-polish-space-form-a-polish-space.md)
- [Product measure by vertical sections](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-measure-vertical.md)
- [Measurable choice of a minimiser](../../../../../Probability/statistical-estimation/minimax-lower-bounds/exists-measurable-argmin.md)

- [Episodic Markov decision process with stage-dependent transitions](../../online-regret-and-exploration/episodic-mdp-with-stage-dependent-transitions.md)
- [Stationary episodic Markov decision process](../../online-regret-and-exploration/is-stationary.md)
- [Value of a Markov policy in a tabular episodic MDP](../../online-regret-and-exploration/value.md)
- [Optimal value of a tabular episodic MDP](../../online-regret-and-exploration/optimal-value.md)
- [Optimal Markov policies exist in a tabular episodic MDP](../../online-regret-and-exploration/exists-value-eq-optimal-value.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

None.

## Sources

- I. Osband, D. Russo and B. Van Roy, [*(More) Efficient Reinforcement Learning via Posterior Sampling*](https://proceedings.neurips.cc/paper_files/paper/2013/file/6a5889bb0190d0211a991f47bb19a777-Paper.pdf), *Advances in Neural Information Processing Systems* 26 (2013), §1, p. 2 and footnote 1 (prior), §2, pp. 2–3 (MDP, policy and value), §3.1, Theorem 1, p. 4 (law of the true MDP), and §4, equations (3)–(4), p. 5 (common initial law). The following conventions specify the joint observations, measurable spaces and ties.
- T. Jaksch, R. Ortner and P. Auer, [*Near-optimal Regret Bounds for Reinforcement Learning*](https://www.jmlr.org/papers/volume11/jaksch10a/jaksch10a.pdf), *Journal of Machine Learning Research* 11 (2010), §1, p. 1563 (independent reward draw).
- D. P. Bertsekas and S. E. Shreve, [*Stochastic Optimal Control: The Discrete Time Case*](https://web.mit.edu/dimitrib/www/SOC_1978.pdf), Academic Press (1978), §7.4, Proposition 7.25 and Corollary 7.25.1, pp. 133–134 (Borel spaces of probability measures).
- ATLAS, `MathlibExt.Probability.Statistics.Assouad.exists_measurable_argmin`, proof in `library/MathlibExt/Probability/Statistics/Assouad.lean`, lines 65–96 at `110892ef91dbc08021499c9b0856d1ceec989bb9` (first choice in a finite order).
