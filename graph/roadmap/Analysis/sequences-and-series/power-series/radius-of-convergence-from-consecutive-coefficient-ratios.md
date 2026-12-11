# Radius of convergence from consecutive coefficient ratios

Let $z_0\in\mathbb C$, and consider the complex power series $\sum_{n=0}^{\infty}a_n(z-z_0)^n$. Its radius of convergence $R\in[0,\infty]$ is the supremum of the radii $r\ge0$ for which the series of nonnegative terms $\sum_{n=0}^{\infty}|a_n|r^n$ converges. Suppose $a_n\ne0$ for all sufficiently large $n$, so the ordinary quotients $a_{n+1}/a_n$ are defined throughout a tail. If their moduli tend to $L\in[0,\infty]$, then

$$
R=\begin{cases}
  1/L & 0<L<\infty,\\
  \infty & L=0,\\
  0 & L=\infty.
\end{cases}
$$

Here $L=\infty$ means the moduli eventually exceed every finite bound. The formula determines the radius, not convergence at a point of its boundary.

## Depends on

- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md): the interior of a finite convergence circle is the disc $|z-z_0|<R$.
- [Convergence of a series in order](../convergence/riemann-rearrangement-theorem/ordered-has-sum.md): the series of nonnegative real terms defining $R$ converges when its partial sums have a finite limit.

## Proof depends on

- [Tail of a geometric series](../convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md): in the convergent part of the ratio test, a geometric tail with ratio less than one majorizes the absolute terms.

## Expansion

Attach the convergence and divergence parts of the ratio test applied to the absolute terms at fixed $r>0$, as invoked in chapter 5, “Taylor Series,” subsection “For complex functions.”

## Sources

- Juan Carlos Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*](https://complex-analysis.com/), English web edition, site version released in 2024, read 11 December 2026 (ISBN 978-0-6485736-0-9), chapter 5, [“Taylor Series,” subsection “For complex functions”](https://complex-analysis.com/content/taylor_series.html#section2), the three coefficient-ratio cases immediately before “Dynamic exploration.”
