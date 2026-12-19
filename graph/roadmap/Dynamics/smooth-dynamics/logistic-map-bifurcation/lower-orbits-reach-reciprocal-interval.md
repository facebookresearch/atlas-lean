# Orbits below the positive fixed point reach $[1/r,p]$

Let $2<r\le 3$, let $f_r(x)=rx(1-x)$ be the [logistic map](logistic-map.md) on $[0,1]$, and let $p=1-1/r$. Starting at any $x_0\in(0,p)$ and following its [forward orbit](../../topological-symbolic-dynamics/preperiodic-points-and-grand-orbits/forward-orbit.md) $x_{n+1}=f_r(x_n)$, the iterates stay in $[0,p)$ until some iterate enters $[1/r,p]$.

## Depends on

- [Logistic Map](logistic-map.md)
- [Forward orbit](../../topological-symbolic-dynamics/preperiodic-points-and-grand-orbits/forward-orbit.md)

## Proof depends on

- [Fixed points and multipliers of the logistic map](fixed-points.md)

## Expansion

- Prove that if $x_0\in(0,1/r)$ and $x_n<x_{n+1}<1/r$ for all $n\ge0$, then $\lim_{n\to\infty}x_n$ is a fixed point of $f_r$ (not covered in Teschl, 2012, Section 11.1, p. 293).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=303), AMS Graduate Studies in Mathematics 140, author's preliminary version, §11.1, p. 293, the claim that iterates stay below $p$ until reaching $[1/r,p]$.
