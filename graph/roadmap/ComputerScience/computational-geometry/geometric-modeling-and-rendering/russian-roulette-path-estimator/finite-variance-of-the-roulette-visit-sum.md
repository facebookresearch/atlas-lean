# Finite variance of the roulette visit sum

Use the [visit sum for signed emissions](roulette-mean-for-signed-emissions.md)
on a finite state set $S$, starting at $i\in S$. Thus $Q_{xy}=(1-q_x)P_{xy}$
with $0 < q_x < 1$ and $P$ stochastic, $T$ is a nonnegative real matrix with
$T_{xy} > 0$ only where $P_{xy} > 0$, and $E\in\mathbb R^S$ is arbitrary.
The score $Z$ sums the weighted emissions at all visits, including repeats
and the stopping state. Define a matrix $K$ by

$$
K_{xy}=\begin{cases}
T_{xy}^2/Q_{xy} & \text{if } Q_{xy} > 0,\\
0 & \text{if } Q_{xy}=0.
\end{cases}
$$

If $\rho(T) < 1$ and $\rho(K) < 1$, where $\rho$ is the maximum modulus of the
complex eigenvalues, the second moment and the variance satisfy

$$
\mathbb E_i[Z^2] < \infty,\qquad
\mathbb E_i[(Z-\mathbb E_i Z)^2] < \infty.
$$

Both expectations are taken in $[0,\infty]$.

## Depends on

- [Mean of the roulette visit sum for signed emissions](roulette-mean-for-signed-emissions.md)
- [Expected value of a random variable](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Extended variance of a real random variable](../../../../Probability/moments/variances-and-covariances/variance-of-a-real-random-variable.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Convergence of the geometric series](../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)

## Expansion

Check the square of the full sum, including products of different visits.
For $\rho(K) < r < 1$, verify the weighted Cauchy–Schwarz bound and the
integrability of its majorant using transport $K/r$ and squared emissions.
Check the passage to the centered moment.

## Sources

See the [roulette references](README.md#sources) for the distinction between
collision scores and terminal payments. The variance result for the visit
sum is derived here.
