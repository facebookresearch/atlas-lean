# Moment thresholds for one-state roulette

Take the [roulette visit sum](roulette-mean-for-signed-emissions.md) on one
state with $P=E=1$, transport $T=t\ge 0$, and stopping probability $0 < q < 1$.
Allow all $t$, including $t\ge 1$. With $N$ the number of moves, the score
is $Z=\sum_{k=0}^N (t/(1-q))^k$, with initial term $1$ even for $t=0$.

In the extended nonnegative reals the mean equals the target series
$\mathbb E Z=\sum_{k=0}^{\infty}t^k$. The first two moments have the
following sharp thresholds.

$$
\mathbb E Z < \infty\ \Longleftrightarrow\ t < 1,\qquad
\mathbb E[Z^2] < \infty\ \Longleftrightarrow\ t^2 < 1-q.
$$

## Depends on

- [Termination of finite-state roulette](finite-state-roulette-termination.md)
- [Mean of the roulette visit sum for signed emissions](roulette-mean-for-signed-emissions.md)
- [Expected value of a random variable](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Finite variance of the roulette visit sum](finite-variance-of-the-roulette-visit-sum.md)
- [Convergence of the geometric series](../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)

## Expansion

Check divergence at both threshold equalities and verify the two obstructions
for $P=E=1$. At $t=1$, $q=1/2$, the target series diverges despite almost
sure termination. At $t=1/2$, $q=4/5$, the target and mean are $2$ but the
second moment is infinite.

## Sources

See the [roulette references](README.md#sources) for the stopping and weight
conventions. The moment thresholds and both examples are derived here.
