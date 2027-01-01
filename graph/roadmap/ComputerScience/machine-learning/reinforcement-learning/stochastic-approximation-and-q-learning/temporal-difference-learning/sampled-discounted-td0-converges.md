# Discounted TD(0) with sampled rewards and transitions converges

Let $M$ be a [Markov decision process](../../../../heuristic-search-and-planning/value-iteration/mdp.md) with a finite nonempty set of states $S$, a set of actions $A$ and [stochastic](../../../../heuristic-search-and-planning/value-iteration/stochastic.md) transition probabilities $P(s, a, s')$, let $0 \le \gamma < 1$, and let $\pi : S \to A$ be a deterministic stationary policy. For each state $s$ let $\kappa_s$ be a probability measure on $\mathbb R \times S$ whose first marginal, the law of the reward, has a finite second moment and mean $r(s, \pi(s))$, the reward of $M$, and whose second marginal, the law of the next state, is $P(s, \pi(s), \cdot)$. Let $V^\pi$ be the [value](../../../../heuristic-search-and-planning/value-iteration/policy-value.md) of $\pi$.

On a probability space with a filtration $(\mathcal F_t)_{t \ge 0}$, let $V_0 \in \mathbb R^S$ be $\mathcal F_0$-measurable. For every time $t$ and state $s$, let the step $\alpha_s(t) \in [0, 1]$ be $\mathcal F_t$-measurable, and let the sample $(R_s(t), Y_s(t)) \in \mathbb R \times S$ be $\mathcal F_{t+1}$-measurable with law $\kappa_s$; for every $t$, the samples of time $t$ are [independent](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md) of each other and of $\mathcal F_t$. TD(0) updates every state $s$ by

$$V_{t+1}(s) = V_t(s) + \alpha_s(t) \bigl( R_s(t) + \gamma V_t(Y_s(t)) - V_t(s) \bigr),$$

so a state with $\alpha_s(t) = 0$ keeps its value. Suppose that almost surely $\sum_{t \ge 0} \alpha_s(t) = \infty$ for every state $s$, and that for some deterministic $C$, almost surely $\sum_{t \ge 0} \alpha_s(t)^2 \le C$ for every state $s$. Then almost surely $V_t \to V^\pi$ as $t \to \infty$.

## Depends on

- [Markov decision process](../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Stochastic Markov decision process](../../../../heuristic-search-and-planning/value-iteration/stochastic.md)
- [Value of a policy](../../../../heuristic-search-and-planning/value-iteration/policy-value.md)
- [Independence of σ-fields, random variables and events](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Filtrations and stopping times](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)

## Proof depends on

- [TD(0) policy evaluation converges](../stochastic-approximation-and-temporal-difference/ae-tendsto-policy-value.md)
- [The noise of sampled Q-learning is centred, with a quadratic second-moment bound](sampled-q-learning-noise.md)
- [Bellman operator of a policy](../../../../heuristic-search-and-planning/value-iteration/policy-bellman.md)

## Sources

- J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*, Machine Learning 16 (1994) 185–202, Section 7: the algorithm (26) and Theorem 4(a) (pp. 198–200), with Assumptions 2 and 3 (p. 188) for the steps, for the problem in which each state $s$ has the single action $\pi(s)$. The source minimizes costs $c = -R$ and draws samples only for the components it updates. <https://www.mit.edu/~jnt/Papers/J052-94-jnt-q.pdf>
- P. Dayan and T. J. Sejnowski, *TD($\lambda$) converges with probability 1*, Machine Learning 14 (1994) 295–301, Section 1 (p. 296): TD is Q-learning when no state offers a choice of action, so the almost sure convergence of Q-learning carries over to TD. <https://papers.cnl.salk.edu/PDFs/TD_lambda_%20Converges%20With%20Probability%201%201994-3747.pdf>
