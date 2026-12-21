# Sample bound for evaluating a fixed policy

There is a universal constant $c>0$ with the following property. Let $S,A$ be nonempty finite state and action sets of a discounted MDP with transition kernel $P$, known rewards in $[0,1]$ and discount $0<\gamma<1$. Fix a deterministic stationary policy $\pi:S\to A$ independently of the transition samples.

For $0<\delta<1$ and $0<\varepsilon\le 1/(1-\gamma)$, take $N\ge1$ independent draws from $P(\cdot\mid s,a)$ at each state-action pair, independently across pairs. Suppose

$$N\ge \frac{c}{(1-\gamma)^3\varepsilon^2}\log\left(\frac{|S|\log(e/(1-\gamma))}{\delta}\right).$$

Let $\widehat V^\pi$ be the policy value in the empirical MDP, with the original rewards, and $V^\pi$ its true value. With probability at least $1-\delta$,

$$\max_{s\in S}|\widehat V^\pi(s)-V^\pi(s)|\le\varepsilon.$$

## Depends on

- [Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Stochastic Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/stochastic.md)
- [Generative model of an MDP](../generative-model-of-an-mdp.md)
- [Empirical MDP](../../../../generative-models/empirical-mdp.md)
- [Probability measure](../../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Value of a policy](../../../../../../heuristic-search-and-planning/value-iteration/policy-value.md)

## Proof depends on

- [Empirical value error for a fixed policy](fixed-policy-empirical-value-error.md)

## Sources

- G. Li, Y. Wei, Y. Chi, Y. Gu and Y. Chen, [Breaking the Sample Size Barrier in Model-Based Reinforcement Learning with a Generative Model](https://proceedings.neurips.cc/paper_files/paper/2020/file/96ea64f3a1aa2fd00c72faacf0cb8ac9-Paper.pdf), *NeurIPS* 33 (2020), §2 and §3, Theorem 2, (11)-(12), p. 5.
- G. Li, Y. Wei, Y. Chi and Y. Chen, [Breaking the Sample Size Barrier in Model-Based Reinforcement Learning with a Generative Model](https://par.nsf.gov/servlets/purl/10501627), *Operations Research* 72(1) (2024), §2.1, §3.2, Theorem 3, (15)-(16), p. 209, and §6.2, Lemma 1 and the paragraph after its proof, p. 212.
