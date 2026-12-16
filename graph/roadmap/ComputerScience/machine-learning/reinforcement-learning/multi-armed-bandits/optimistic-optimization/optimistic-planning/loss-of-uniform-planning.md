# Loss of uniform planning

Let $0 < \gamma < 1$ and let the action set have $K \ge 2$ elements.

1. For every deterministic system, initial state and reward function as in the
   [planning tree](planning-tree-of-a-deterministic-system.md), and every $n \ge 0$, the
   [loss](loss-of-a-recommended-action.md) of [uniform planning](uniform-planning.md) after $n$ rounds satisfies

    $$
    r_n \le \frac{1}{\gamma (1 - \gamma)} \bigl(n (K - 1) + 1\bigr)^{-\log(1/\gamma)/\log K}.
    $$

2. For every $n \ge 2$ and every choice of the rules of uniform planning, which see only what the algorithm has
   computed, there are a deterministic system with $K$ actions, an initial state and a reward function for which the
   loss after $n$ rounds satisfies

    $$
    r_n \ge \frac{\gamma}{1 - \gamma} \bigl(n (K - 1) + 1\bigr)^{-\log(1/\gamma)/\log K}.
    $$

The powers with exponent $-\log(1/\gamma)/\log K$ are real powers.

Hren and Munos state the theorem for $0 \le \gamma < 1$ and any number of actions; its bounds divide by $\gamma$ and by
$\log K$, so they are stated here for $0 < \gamma < 1$ and $K \ge 2$, which the proof uses. In item 2 they choose the
rewards node by node in the planning tree, which a reward function on states allows when distinct nodes lead to distinct
states (for instance when the states are the finite sequences of actions), and the branch that carries the rewards
depends on the rules of the algorithm; item 2 therefore lets the system be chosen with the reward function, after the
rules. The rules must not see more than the algorithm has computed: a rule that could pick, among tied actions, one of
largest value would have zero loss.

## Depends on

- [Planning tree of a deterministic system](planning-tree-of-a-deterministic-system.md)
- [Loss of a recommended action](loss-of-a-recommended-action.md)
- [Uniform planning](uniform-planning.md)
- [Real power of a real number](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)

## Proof depends on

- [Planning tree of a deterministic system](planning-tree-of-a-deterministic-system.md)
- [Uniform planning](uniform-planning.md)
- [Closed form of a finite geometric sum](../../../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geom-sum-eq.md)
- [Number of functions between finite sets](../../../../../../Combinatorics/elementary-enumeration/number-of-functions-between-finite-sets.md)
- [Tail of a geometric series](../../../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md)

## Sources

- J.-F. Hren and R. Munos, *Optimistic planning of deterministic systems*, Recent Advances in Reinforcement Learning
  (EWRL 2008), Lecture Notes in Computer Science, Springer, 2008, pp. 151–164,
  [DOI 10.1007/978-3-540-89722-4_12](https://doi.org/10.1007/978-3-540-89722-4_12); author copy
  [HAL hal-00830182v1](https://hal.science/hal-00830182v1), with the page numbers of that copy: Section 3.3, Theorem 1
  and its proof (pp. 6–7).
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129; author copy
  [HAL hal-00747575v5](https://hal.science/hal-00747575v5): Section 5.1.4, equations (5.3) and (5.4) (p. 95).
