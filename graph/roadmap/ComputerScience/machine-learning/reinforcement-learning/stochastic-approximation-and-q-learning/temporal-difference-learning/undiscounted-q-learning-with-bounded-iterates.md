# Undiscounted Q-learning converges when its iterates stay bounded

Let $S$ be a finite set of states containing a state $\bar s$, let each state $s$ have a finite nonempty set $U(s)$ of actions, and let $p(s, a, s')$ be transition probabilities, nonnegative with $\sum_{s'} p(s, a, s') = 1$. For each pair $(s, a)$ with $a \in U(s)$ let $\kappa_{s,a}$ be a probability measure on $\mathbb R \times S$, the joint law of the cost and the next state, whose first marginal has a finite variance and mean $\bar c(s, a)$ and whose second marginal is $p(s, a, \cdot)$. The state $\bar s$ is absorbing and cost-free: $p(\bar s, a, \bar s) = 1$ and the cost under $\kappa_{\bar s, a}$ is $0$ almost surely, for every $a \in U(\bar s)$.

A stationary policy is a map $\pi$ with $\pi(s) \in U(s)$ for every $s$; it is proper if, for the Markov chain $(s_t)$ with transition probabilities $p(s, \pi(s), \cdot)$, the probability that $s_t = \bar s$ tends to $1$ as $t \to \infty$ from every initial state. Its cost-to-go is $V^\pi(s) = \limsup_{T \to \infty} \mathbb E\bigl[\sum_{t=0}^{T} \bar c(s_t, \pi(s_t)) \bigm| s_0 = s\bigr]$, $V^*(s) = \inf_\pi V^\pi(s)$ over stationary policies, and $Q^*(s, a) = \bar c(s, a) + \sum_{s'} p(s, a, s') V^*(s')$.

Suppose that some stationary policy is proper and that every stationary policy $\pi$ that is not proper has $V^\pi(s) = +\infty$ for at least one state $s$. On a probability space with a filtration $(\mathcal F_t)_{t \ge 0}$, let $Q_0$, a vector indexed by the pairs $(s, a)$ with $a \in U(s)$, be $\mathcal F_0$-measurable with $Q_0(\bar s, a) = 0$ for every $a \in U(\bar s)$. For every time $t$ and pair $i = (s, a)$, let the step $\alpha_i(t) \in [0, 1]$ be measurable with respect to $\mathcal F_t$ and the sample $(C_i(t), Y_i(t))$ be $\mathcal F_{t+1}$-measurable with law $\kappa_i$, the samples of time $t$ being [independent](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md) of each other and of $\mathcal F_t$. Q-learning updates every pair by

$$Q_{t+1}(s, a) = Q_t(s, a) + \alpha_i(t) \Bigl( C_i(t) + \min_{a' \in U(Y_i(t))} Q_t\bigl(Y_i(t), a'\bigr) - Q_t(s, a) \Bigr).$$

If almost surely $\sum_{t \ge 0} \alpha_i(t) = \infty$ for every pair $i$, for a deterministic constant $C$ almost surely $\sum_{t \ge 0} \alpha_i(t)^2 \le C$ for every pair $i$, and almost surely the sequence $(Q_t)$ is bounded, then almost surely $Q_t \to Q^*$ as $t \to \infty$.

## Depends on

- [Independence of σ-fields, random variables and events](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Filtrations and stopping times](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Markov chain with respect to a filtration](../../../../../Probability/markov-chains/chapman-kolmogorov-equations/is-markov-chain.md)

## Proof depends on

- [Tsitsiklis (1994), Theorem 2](../stochastic-approximation-and-temporal-difference/ae-tendsto-of-monotone.md)
- [The noise of sampled Q-learning is centred, with a quadratic second-moment bound](sampled-q-learning-noise.md)

## Expansion

A good expansion adds a page for the order conditions of Tsitsiklis's Assumption 4 (p. 189) for the Q-learning map whose components at the pairs of $\bar s$ are replaced by $0$, under the two conditions on policies above: monotonicity, continuity, a unique fixed point and the shift inequalities. Tsitsiklis asserts them (p. 199) from the corresponding properties of the dynamic programming operator in Bertsekas and Tsitsiklis (1989) (not read; unverified) and Bertsekas and Tsitsiklis (1991) (not read; unverified). It also needs a page showing that this fixed point is $Q^*$; on the state values, Tsitsiklis states (p. 197), from the same two works, that under these conditions, among the functions of the states that vanish at $\bar s$, $V^*$ is the only one the dynamic programming operator leaves unchanged. The page [Bellman's equation for stochastic shortest path problems](../../../../heuristic-search-and-planning/stochastic-shortest-path-problems/bellman-ssp.md) states the uniqueness part for that operator, in a model of the states other than $\bar s$ with substochastic transitions and rewards to maximize, under conditions stated with [proper policies](../../../../heuristic-search-and-planning/stochastic-shortest-path-problems/proper.md) of that model.

## Sources

- J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*, Machine Learning 16 (1994) 185–202, Section 7: the undiscounted model and proper policies (p. 197), Assumption 7 (p. 197), the algorithm (26) (p. 198) and Theorem 4(c) (p. 200), with Assumptions 2 and 3 (p. 188) for the steps. The source draws samples only for the pairs it updates. <https://www.mit.edu/~jnt/Papers/J052-94-jnt-q.pdf>
- D. P. Bertsekas and J. N. Tsitsiklis, *Parallel and Distributed Computation: Numerical Methods*, Prentice Hall (1989) (not read; unverified).
- D. P. Bertsekas and J. N. Tsitsiklis, *An analysis of stochastic shortest path problems*, Mathematics of Operations Research 16 (1991) 580–595 (not read; unverified).
