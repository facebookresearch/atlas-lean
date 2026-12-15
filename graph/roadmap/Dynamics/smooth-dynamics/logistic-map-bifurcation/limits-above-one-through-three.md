# Limits of logistic iterates for $1<r\le 3$

Fix $1<r\le 3$. Start at any $x_0\in[0,1]$ and iterate $x_{n+1}=r x_n(1-x_n)$. The limit is determined by whether the starting point is an endpoint:

$$
\lim_{n\to\infty}x_n=
\begin{cases}
0, & x_0\in\{0,1\},\\
1-1/r, & 0<x_0<1.
\end{cases}
$$

## Depends on

- [Logistic Map](logistic-map.md)
- [Forward orbit](../../topological-symbolic-dynamics/preperiodic-points-and-grand-orbits/forward-orbit.md)
- [Fixed points and multipliers of the logistic map](fixed-points.md)

## Proof depends on

- [One-step error at the positive logistic fixed point](one-step-error-at-the-positive-fixed-point.md)
- [Two-step error at the positive logistic fixed point](two-step-error-at-the-positive-fixed-point.md)

## Expansion

Attach the interval estimates and the even- and odd-iterate limit argument used with (11.3)–(11.4) in §11.1, p. 293.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=303), AMS Graduate Studies in Mathematics 140, author's preliminary version, §11.1, pp. 292–293, the two stable sets specified just before (11.3) and the argument ending after (11.4); §10.2, (10.16) on p. 282 and the stable-set definition on p. 283.
