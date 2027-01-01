# Termination of finite-state roulette

Let $S$ be a finite set, $i\in S$ a start state, and $P$ a nonnegative real
matrix on $S\times S$ with each row summing to $1$. Fix $0 < q_x < 1$ for every
$x\in S$. At each visit to $x$, given the history so far, the walk stops with
probability $q_x$. On survival it chooses $y$ with probability $P_{xy}$.
Thus the probability of making the move to $y$ is $Q_{xy}=(1-q_x)P_{xy}$.

Write $\Pr_i$ for probability from $i$ and $N$ for the number of moves before
stopping, with $N=\infty$ if the walk never stops. Then $\Pr_i(N < \infty)=1$,
and for every integer $n\ge 0$,

$$
\Pr_i(N\ge n)
=\sum_{x_1,\ldots,x_n\in S}\prod_{k=0}^{n-1}Q_{x_k x_{k+1}}
\le \left(1-\min_{x\in S}q_x\right)^n,\qquad x_0=i.
$$

At $n=0$ the single empty product is $1$. A completed path with $N$ moves
has $N+1$ states, including the start and the stopping state.

## Depends on

- [Stochastic matrix](../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md)
- [Continuation kernel of a stopped Markov chain](../../../../Probability/laws-of-large-numbers/russian-roulette-path-weights-and-masses/step-kernel.md)
- [Law of completed paths from a start state](../../../../Probability/laws-of-large-numbers/roulette-path-law/path-pmf.md)
- [Survival mass of paths of length n](../../../../Probability/laws-of-large-numbers/russian-roulette-path-weights-and-masses/survival-mass.md)

## Proof depends on

- [Tail mass of the completed-path law](../../../../Probability/laws-of-large-numbers/roulette-path-law/tail-mass-of-completed-paths.md)
- [Geometric bound on survival mass](../../../../Probability/laws-of-large-numbers/russian-roulette-path-weights-and-masses/geometric-bound-on-survival-mass.md)
- [Convergence of the geometric series](../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)

## Expansion

Check the tail identity against the completed-path law, including the shift
from states to moves. Verify the uniform row bound and use it to rule out
an infinite walk.

## Sources

See the [roulette references](README.md#sources) for the stopping and
continuation conventions. The termination result is derived here.
