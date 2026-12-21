# Inhomogeneous absorbing Markov chain of a stage-structured model

Let $d$ be a number of
stages, $B(0), B(1), \dots$ real $d \times d$ matrices that are column sub-stochastic, with
nonnegative entries and columns summing to at most $1$ (in the model, $B_{ij}(n)$ is the probability
of moving from stage $j$ to stage $i$ between times $n$ and $n + 1$), and $v \in \mathbb R^d$ a
probability vector. Add to the stages a death state $\dagger$, and let $C(n)$ be the transition
matrix on the stages and $\dagger$ with $C(n)_{ij} = B_{ij}(n)$ and
$C(n)_{\dagger j} = b_j(n) = 1 - \sum_i B_{ij}(n)$ for stages $i$ and $j$, $C(n)_{i \dagger} = 0$
and $C(n)_{\dagger \dagger} = 1$. A sequence of random variables $X_0, X_1, \dots$ on a probability
space with the measure $P$, with values in the stages and $\dagger$, is the inhomogeneous absorbing
Markov chain with the transition matrices $B(n)$ and the initial distribution $v$ if every event
$\{X_n = s\}$ is measurable and, for every $n \in \mathbb N_0$ and all states $x_0, \dots, x_n$,

$$P\{X_0 = x_0, \dots, X_n = x_n\} = v(x_0) \prod_{k=0}^{n-1} C(k)_{x_{k+1} x_k},$$

where $v(\dagger) = 0$.

## Sources

- introduced here, for the inhomogeneous absorbing Markov chain of G. Chappelle, A. Hastings and M. Rasmussen, "Occupancy times for time-dependent stage-structured models", Journal of Mathematical Biology 84(3) (2022), 16, https://doi.org/10.1007/s00285-022-01713-7, Section 2, which is stated there for column sub-stochastic matrices $B(n)$ and a probability vector $v$, with the death state $d + 1$ and the transition matrices $C(n)$.
