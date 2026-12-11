# Nonconstant branch at a zero with finite travel time

Let $f:\mathbb R\to\mathbb R$ be continuous, $f(c)=0$, and suppose $f$ has no zero on $(c,c+\varepsilon]$ for some $\varepsilon>0$. If the improper integral $T=\int_c^{c+\varepsilon}dv/f(v)$ is finite, the equation $x'=f(x)$ with $x(0)=c$ has a branch distinct from the constant solution. On the time interval between $0$ and $T$ it is the inverse of $u\mapsto F_c(u)$ on $[c,c+\varepsilon]$, taking the value $c$ at time $0$. The branch lies to the right of $c$ for positive times when $f>0$ there, and for negative times when $f<0$ there. At $t=0$ this inverse has one-sided derivative $f(c)=0$. Taking $x(t)=c$ on the other side of $0$ therefore gives a nonconstant $C^1$ solution on an open interval containing $0$.

## Depends on

- [Reciprocal time coordinate](reciprocal-time-coordinate.md)

## Proof depends on

- [Derivative of an interval integral at the upper endpoint](../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): differentiate the primitive only at interior states where $f$ is nonzero. Locally split off the finite improper part at an interior state $u_0$ and differentiate the ordinary integral from $u_0$ to $u$.
- [Inverse function theorem](../../../calculus-in-normed-spaces/inverse-function-theorem.md)
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-theorem.md): at the zero endpoint the interior derivative of the inverse tends to $f(c)=0$.

## Expansion

Attach the extension of the strictly monotone reciprocal primitive and its inverse to the zero endpoint in (1.31)–(1.32), including the limiting derivative there, p. 10.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=21), AMS Graduate Studies in Mathematics 140, §1.3, (1.20)–(1.25), p. 9, and (1.30)–(1.32), p. 10 (constant solution and inverse on the adjacent interval).
