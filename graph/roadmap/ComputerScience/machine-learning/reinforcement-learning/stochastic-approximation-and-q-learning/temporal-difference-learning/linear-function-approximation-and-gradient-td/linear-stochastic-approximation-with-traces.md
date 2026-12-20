# Linear stochastic approximation with Markov eligibility traces

Let $(i_t)_{t\ge0}$ be a Markov chain on a finite nonempty set $S$ with arbitrary
initial law, irreducible aperiodic transition matrix $P$ and stationary distribution
$\pi$. Take $d\ge0$, a trace decay $0\le q<1$, and functions
$f:S\to\mathbb R^d$, $h:S\times S\to\mathbb R^d$ and $c:S\times S\to\mathbb R$.
Use the [trace](markov-trace-moments.md) $z_t=\sum_{k=0}^t q^k f(i_{t-k})$.
Let $F$ have rows $f(i)^\top$, and let $U$ have rows
$\sum_j P_{ij}[h(i,j)^\top, c(i,j)]$. With $I$ the identity on $\mathbb R^S$, split
the limiting mean into its first $d$ columns and its last column:

$$
[A,b]=F^\top\operatorname{diag}(\pi)(I-qP)^{-1}U.
$$

Suppose $v^\top A v<0$ for every nonzero $v\in\mathbb R^d$. Symmetry is not required.
Let $(\alpha_t)_{t\ge0}$ be deterministic positive real numbers with
$\sum_t\alpha_t=\infty$ and $\sum_t\alpha_t^2<\infty$. Starting at any
$x_0\in\mathbb R^d$, set

$$
x_{t+1}=x_t+\alpha_t z_t\bigl(h(i_t,i_{t+1})^\top x_t+c(i_t,i_{t+1})\bigr).
$$

Then $Ax+b=0$ has a unique solution and $x_t$ converges to it almost surely.
No monotonicity of the steps or prior bound on the iterates is assumed.
For $d=0$ there is only the zero vector.

## Expansion

The probabilistic step is simultaneous control of weighted coefficient sums on
successive blocks of prescribed total step size. The deterministic step compares
one block to the affine mean recursion, with an error estimate that allows the
starting norm of the block to be arbitrarily large.

## Depends on

- [Finite-state Markov chain](../../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/is-finite-markov-chain.md)
- [Trace and limiting mean matrix](markov-trace-moments.md)

## Proof depends on

- [Weighted second-moment bound for trace products](markov-trace-moments.md)
- [A nonnegative function with finite integral is finite almost everywhere](../../../../../../Probability/concentration-inequalities/markov-s-inequality/ae-lt-top.md)

## Sources

- Derived here for the trace convention of [Markov trace moments](markov-trace-moments.md).
