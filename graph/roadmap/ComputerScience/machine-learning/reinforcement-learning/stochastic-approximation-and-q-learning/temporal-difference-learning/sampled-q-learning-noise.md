# The noise of sampled Q-learning is centred, with a quadratic second-moment bound

Let $S$ be a finite set of states and, for each state $s$, let $U(s)$ be a finite nonempty set of actions; let $\mathcal P = \{(s, a) : s \in S,\ a \in U(s)\}$, and fix $0 \le \gamma \le 1$. For each pair $i \in \mathcal P$ let $\kappa_i$ be a probability measure on $\mathbb R \times S$ whose first marginal has a finite second moment. Write $r_i$ and $\sigma_i^2$ for the mean and the variance of this first marginal, the law of the reward, and $p_i(s')$ for the $\kappa_i$-probability that the second coordinate, the next state, equals $s'$.

On a probability space, let $\mathcal G \subseteq \mathcal H$ be σ-fields, let $Q = (Q(j))_{j \in \mathcal P}$ be a $\mathcal G$-measurable random vector, fix a pair $i \in \mathcal P$, and let $(R, Y)$ be an $\mathcal H$-measurable random variable with values in $\mathbb R \times S$ that has law $\kappa_i$ and is [independent](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md) of $\mathcal G$. Set

$$w = R + \gamma \max_{a \in U(Y)} Q(Y, a) - r_i - \gamma \sum_{s' \in S} p_i(s') \max_{a \in U(s')} Q(s', a).$$

Then $w$ is $\mathcal H$-measurable and satisfies the [noise contract](../noise-averaging/is-centered-noise.md) for $\mathcal G$ with the envelope $2\sigma_i^2 + 2 \max_{j \in \mathcal P} Q(j)^2$: almost surely, the conditional expectations given $\mathcal G$, with values in $[0, \infty]$, of the positive part $\max(w, 0)$ and of the negative part $\max(-w, 0)$ are equal, and the conditional expectation of $w^2$ given $\mathcal G$ is at most $2\sigma_i^2 + 2 \max_{j \in \mathcal P} Q(j)^2$.

## Depends on

- [Independence of σ-fields, random variables and events](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Noise contract](../noise-averaging/is-centered-noise.md)

## Proof depends on

- [Conditional expectation of an independent function](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-of-an-independent-variable.md)
- [Pull-out property of the conditional Lebesgue expectation](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/cond-lexp-mul-of-measurable-left.md)

## Expansion

A good expansion adds a page for the step that computes a conditional expectation given $\mathcal G$ of a function of $Q$ and of $(R, Y)$ by integrating against $\kappa_i$ with $Q$ held fixed; Tsitsiklis uses this step without proof (p. 198, the bracketed remark after equation (28)).

## Sources

- J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*, Machine Learning 16 (1994) 185–202, Section 7, pp. 198–199: the noise term of equation (28), Assumption 2(d) for it, and its conditional second moment, with the factor $2$ when the cost and the next state are dependent. The source minimizes costs $c = -R$ and writes the first condition as $E[w \mid \mathcal F(t)] = 0$. Equation (28) as printed omits the discount factor of the successor term, which (26) and (27) carry; the statement keeps it. <https://www.mit.edu/~jnt/Papers/J052-94-jnt-q.pdf>
