# A continuous local martingale of finite variation is constant

Let $M$ be a real continuous local martingale for a filtration satisfying the usual conditions. Suppose that almost surely its paths have finite total variation on every bounded interval. Then $M$ is indistinguishable from the constant-in-time process $M_0$: with probability one, $M_t=M_0$ for every $t\ge 0$.

## Proof

Subtract $M_0$ and stop when the total variation first reaches $n$. The resulting process $X$ starts at zero and is a bounded martingale with total variation at most $n$. Fix $t>0$. Along uniform partitions of $[0,t]$, the sum of squared increments of $X$ tends to zero: it is at most $n$ times the largest absolute increment, which tends to zero by continuity. The sums are bounded by $n^2$, but each has expectation $\mathbb E[X_t^2]$ by orthogonality of martingale increments. Dominated convergence gives $X_t=0$ almost surely. Apply this first at all nonnegative rational times and then use continuity. The stopping times tend to infinity almost surely, so removing the stops proves the assertion for $M$.

## Depends on

- [Local martingales and localization](local-martingales-and-localization.md)
- [Bounded variation on a set](../../../MeasureTheory/real-functions/bounded-variation-and-total-variation/bounded-variation-on.md)

## Proof depends on

- [Quadratic sums of a continuous function of bounded variation vanish](../../stochastic-calculus/quadratic-variation-of-brownian-motion/tendsto-sum-sq-increments-of-bounded-var.md)
- [Orthogonality of martingale increments](../square-integrable-martingales/integral-sub-mul-eq-zero.md)

## Sources

- M. Cornec and B. Milch, [*Local Martingales and Quadratic Variation*](https://www.stat.berkeley.edu/~pitman/s205s03/lecture23.pdf), Berkeley Stat 205B, Lecture 23 (2003), Proposition 23.1 and its proof on p. 23-2.
- A. Eberle, [*Stochastic Analysis*](https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Andreas_Eberle/StoAn_19/StochasticAnalysis2019.pdf), November 1, 2019, §6.3, Corollary 6.22 (finite-variation consequence).
