# MDP optimal-value decision is P-hard

Both [MDP value-threshold problems](mdp-value-threshold-problems.md) are **P-complete under log-space many-one reductions**. In each problem the input explicitly lists the rational transition probabilities and rewards of a finite Markov decision process, an initial state $s$ and a rational threshold $b$. Numeric data are binary except for the horizon.

1. **Discounted infinite horizon.** Given a rational discount $0<\gamma<1$, decide whether the optimal expected discounted reward from $s$ is at least $b$.
2. **Finite horizon.** Given $H$ in unary, decide whether the optimal expected total reward from $s$ over $H$ steps is at least $b$.

The polynomial-time upper bounds use linear programming for the discounted value and backward induction for the finite-horizon value. The latter bound is not polynomial in the input length when $H$ is written in binary; the second claim does not cover that encoding. For hardness, both problems admit a [reduction](circuit-reduction-to-mdp-value.md) from [monotone circuit value](monotone-circuit-value.md) with threshold zero.

## Depends on

- [MDP value-threshold problems](mdp-value-threshold-problems.md)
- [P-completeness under log-space many-one reductions](p-completeness-under-log-space-reductions.md)

## Proof depends on

- [Optimality of the dynamic programming algorithm](../optimality-of-stationary-policies/is-greatest-n-stage-value.md): backward induction with discount $1$ and zero terminal value
- [Optimality of stationary policies](../optimality-of-stationary-policies/is-greatest-markov-value.md): the infinite-horizon optimum over Markov policies
- [LP formulation and occupancy-measure duality](lp-formulation-and-occupancy-measure-duality.md): the primal optimum gives the discounted values
- [Linear programs are solvable in polynomial time](../../../Geometry/convex-geometry/linear-and-integer-optimization/polynomial-time-linear-programming/linear-programs-are-solvable-in-polynomial-time.md): optimization with rational data
- [Monotone circuit value is P-complete](monotone-circuit-value-p-complete.md)
- [From monotone circuit value to MDP value thresholds](circuit-reduction-to-mdp-value.md)
- [Composition of log-space many-one reductions](log-space-reductions-compose.md)

## Sources

- C. H. Papadimitriou and J. N. Tsitsiklis, *The Complexity of Markov Decision Processes*, Mathematics of Operations Research 12(3), 1987, §2, pp. 443–444, and §3, Theorem 1, its proof and the discussion following it, pp. 444–445. The finite-horizon theorem uses data for every stage; the hardness construction already has time-independent data. The authors minimize costs, the negatives of the rewards here. <https://www.mit.edu/~jnt/Papers/J016-87-mdp-complexity.pdf>
- M. L. Littman, T. L. Dean and L. P. Kaelbling, *On the Complexity of Solving Markov Decision Problems*, UAI 1995, §§2–3 and §4.1, pp. 394–396, especially equation (4) and the bit-size analysis of the discounted linear program. <https://arxiv.org/abs/1302.4971v1>
- N. Balaji, S. Kiefer, P. Novotný, G. A. Pérez and M. Shirmohammadi, *On the Complexity of Value Iteration*, ICALP 2019, full version, §1, pp. 2–4, equation (1), and §2.1, p. 6 (backward recurrence for optimal rewards and the distinction between polynomial and binary horizons). <https://arxiv.org/abs/1807.04920v3>
