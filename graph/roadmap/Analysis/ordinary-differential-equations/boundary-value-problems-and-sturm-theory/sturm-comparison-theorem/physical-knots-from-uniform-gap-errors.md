# Physical knots from uniform gap errors

Let $f$ be continuous and real on $[0,1]$, set $S(t)=\int_0^t f(s)\,ds$, and let $X\in C^2([0,1];\mathbb R)$. For a sequence of partitions $0=y_{n,0}<\cdots<y_{n,n}=1$ with $n\to\infty$, set $\ell_{n,j}=y_{n,j+1}-y_{n,j}$ and $x_{n,j}=X(y_{n,j})$. Assume

$$
\max_{j<n}\sup_{t\in[y_{n,j},y_{n,j+1}]}|2\pi^2n^2(n\ell_{n,j}-1)-f(t)|\to0.
$$

Then

$$
\begin{aligned}
\max_{0\le j\le n}|2\pi^2n^2(y_{n,j}-j/n)-S(j/n)|&\to0,\\
\max_{0\le j\le n}|2\pi^2n^2(x_{n,j}-X(j/n))-X'(j/n)S(j/n)|&\to0.
\end{aligned}
$$

The piecewise linear interpolants through $(j/n,x_{n,j})$ converge uniformly to $X$.

## Depends on

- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Taylor's theorem with the Lagrange remainder](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)
- [Continuity on a compact uniform space implies uniform continuity](../../../../Topology/uniform-spaces/the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md)
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)

## Expansion

Bound all prefix sums by the same error before expanding $X$ at the uniform knots.

## Sources

Derived here.
