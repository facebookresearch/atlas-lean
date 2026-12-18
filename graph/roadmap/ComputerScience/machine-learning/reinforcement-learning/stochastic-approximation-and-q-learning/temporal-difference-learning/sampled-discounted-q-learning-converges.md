# Discounted Q-learning with sampled rewards and transitions converges

Let $M$ be a [Markov decision process](../../../../heuristic-search-and-planning/value-iteration/mdp.md) with a finite nonempty set of states $S$, a finite nonempty set of actions $A$ and [stochastic](../../../../heuristic-search-and-planning/value-iteration/stochastic.md) transition probabilities $P(s, a, s')$, and let $0 \le \gamma < 1$. Let $\kappa$ be a [reward–transition kernel](../../distributional-reinforcement-learning/return-distributions-and-policy-evaluation/reward-and-transition-kernel-mdp.md) for the states $S$, all of whose subsets are measurable, and the actions $A$, such that for every pair $i = (s, a)$ the reward under $\kappa_i = \kappa(\cdot \mid s, a)$ has a finite second moment and the next state has law $P(s, a, \cdot)$, and let the reward $r(s, a)$ of $M$ be the mean of that reward. Let $Q^*$ be the [optimal action value](return-based-off-policy-learning/optimal-action-value-fixed-point.md) of $M$.

On a probability space with a filtration $(\mathcal F_t)_{t \ge 0}$, let $Q_0 \in \mathbb R^{S \times A}$ be $\mathcal F_0$-measurable. For every time $t$ and pair $i$, let the step $\alpha_i(t) \in [0, 1]$ be $\mathcal F_t$-measurable, and let the sample $(R_i(t), Y_i(t)) \in \mathbb R \times S$ be $\mathcal F_{t+1}$-measurable with law $\kappa_i$; for every $t$, the samples of time $t$ are [independent](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md) of each other and of $\mathcal F_t$. Q-learning updates every pair $i = (s, a)$ by

$$Q_{t+1}(s, a) = Q_t(s, a) + \alpha_i(t) \Bigl( R_i(t) + \gamma \max_{a' \in A} Q_t\bigl(Y_i(t), a'\bigr) - Q_t(s, a) \Bigr),$$

so a pair with $\alpha_i(t) = 0$ keeps its value. Suppose that almost surely $\sum_{t \ge 0} \alpha_i(t) = \infty$ for every pair $i$, and that for some deterministic $C$, almost surely $\sum_{t \ge 0} \alpha_i(t)^2 \le C$ for every pair $i$. Then almost surely $Q_t \to Q^*$ as $t \to \infty$.

## Depends on

- [Markov decision process](../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Stochastic Markov decision process](../../../../heuristic-search-and-planning/value-iteration/stochastic.md)
- [Reward–transition kernel](../../distributional-reinforcement-learning/return-distributions-and-policy-evaluation/reward-and-transition-kernel-mdp.md)
- [The optimal action value is the unique fixed point of the Q-function optimality operator](return-based-off-policy-learning/optimal-action-value-fixed-point.md)
- [Independence of σ-fields, random variables and events](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Filtrations and stopping times](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)

## Proof depends on

- [Q-learning converges](../stochastic-approximation-and-temporal-difference/ae-tendsto-optimal-q.md)
- [The noise of sampled Q-learning is centred, with a quadratic second-moment bound](sampled-q-learning-noise.md)
- [Q-function Bellman optimality operator](return-based-off-policy-learning/q-function-bellman-optimality-operator.md)
- [The optimal action value is the unique fixed point of the Q-function optimality operator](return-based-off-policy-learning/optimal-action-value-fixed-point.md)

## Sources

- J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*, Machine Learning 16 (1994) 185–202, Section 7: the algorithm (26) and Theorem 4(a) (pp. 198–200), with Assumptions 2 and 3 (p. 188) for the steps. The source minimizes costs $c = -R$, lets the set of actions depend on the state and draws samples only for the pairs it updates. <https://www.mit.edu/~jnt/Papers/J052-94-jnt-q.pdf>
- C. J. C. H. Watkins and P. Dayan, *Technical note: Q-learning*, Machine Learning 8 (1992) 279–292, the Theorem of Section 2 (p. 282): the same conclusion when one pair is updated at each step, the rewards are bounded, $0 < \gamma < 1$, and the learning rates lie in $[0, 1)$ and satisfy condition (3) at every pair. <http://www.gatsby.ucl.ac.uk/~dayan/papers/cjch.pdf>
