# Convergence of logistic iterates with one-step ratios in $(-1,1)$

Let $1<r\le 3$ and start at $x_0\in(0,1)$, iterating $x_{n+1}=rx_n(1-x_n)$. If $|1-rx_n|<1$ for every $n\ge 0$, then $\lim_{n\to\infty}x_n=p$, where $p=1-1/r$ is the positive [fixed point](../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point.md). In particular, for $1<r\le 2$, every starting point $x_0\in(0,1)$ converges to $p$.

## Depends on

- [Logistic Map](logistic-map.md)
- [Forward orbit](../../topological-symbolic-dynamics/preperiodic-points-and-grand-orbits/forward-orbit.md)
- [Fixed points and multipliers of the logistic map](fixed-points.md)
- [The fixed point of a contracting map](../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point.md)

## Proof depends on

- [One-step error at the positive logistic fixed point](one-step-error-at-the-positive-fixed-point.md)

## Expansion

- Prove that $|1-rx_n|$ is bounded above by a constant strictly below $1$, uniformly in $n$ (not covered in Teschl, Section 11.1, p. 293).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=303), AMS Graduate Studies in Mathematics 140, author's preliminary version, §11.1, p. 293, the one-step ratio bound around (11.3) with the convergence claim for $1<r\le 2$ and for orbits staying where the ratio lies in $(-1,1)$.
