# Quadratic energy balance in the Liénard plane

Let $t\mapsto (x(t),y(t))$ solve $\dot x=y-f(x)$, $\dot y=-x$, where $f\in C^1(\mathbb R)$ and $f(0)=0$. At every time of the solution, the quadratic energy changes at the rate

$$
\frac{d}{dt}\left(\frac{x(t)^2+y(t)^2}{2}\right)=-x(t)f(x(t)).
$$

## Depends on

- [Planar Liénard system with linear restoring term](planar-lienard-system.md)
- [Forward solution of an autonomous ODE](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/is-forward-solution.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Orbital derivative](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/lyapunov-s-direct-method-decay-bounds-for-trajec/has-deriv-within-at-comp.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=227), AMS Graduate Studies in Mathematics 140, author's preliminary version, §7.2, pp. 215–216, the circuit system (7.23), power balance (7.24)–(7.25), and their scaled form (7.26)–(7.27).
