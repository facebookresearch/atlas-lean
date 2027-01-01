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

Hren and Munos state the theorem for $0 \le \gamma < 1$ and any number of actions, and in item 2 they choose only the
reward function. Here $0 < \gamma < 1$ and $K \ge 2$, and item 2 chooses the system together with the reward function,
after the rules of the algorithm.

## Depends on

- [Planning tree of a deterministic system](planning-tree-of-a-deterministic-system.md)
- [Loss of a recommended action](loss-of-a-recommended-action.md)
- [Uniform planning](uniform-planning.md)
- [Real power of a real number](../../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Real logarithm](../../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Planning tree of a deterministic system](planning-tree-of-a-deterministic-system.md)
- [Uniform planning](uniform-planning.md)
- [Closed form of a finite geometric sum](../../../../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geom-sum-eq.md)
- [Number of functions between finite sets](../../../../../../../Combinatorics/elementary-enumeration/number-of-functions-between-finite-sets.md)
- [Tail of a geometric series](../../../../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md)
- [Real power of a real number](../../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Logarithm to a base](../../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithms-to-an-arbitrary-base/change-of-base-with-a-total-real-logarithm.md)
- [A logarithm to a base above one lies below a number exactly when the argument lies below the power](../../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/logb-lt-iff-lt-rpow.md)
- [A number is at most a logarithm to a base above one exactly when the power is at most the argument](../../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/le-logb-iff-rpow-le.md)
- [Logarithm of a reciprocal](../../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log-inv.md)
- [Real power with a natural exponent](../../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-nat-cast.md)
- [Real powers of a base at most one decrease with the exponent](../../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-le-rpow-of-exponent-ge.md)

## Sources

- J.-F. Hren and R. Munos, *Optimistic planning of deterministic systems*, Recent Advances in Reinforcement Learning
  (EWRL 2008), Lecture Notes in Computer Science, Springer, 2008, pp. 151–164,
  [DOI 10.1007/978-3-540-89722-4_12](https://doi.org/10.1007/978-3-540-89722-4_12); author copy
  [HAL hal-00830182v1](https://hal.science/hal-00830182v1), with the page numbers of that copy: Section 3.3, Theorem 1
  and its proof (pp. 6–7).
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129; author copy
  [HAL hal-00747575v5](https://hal.science/hal-00747575v5): Section 5.1.4, equations (5.3) and (5.4) (p. 95).
