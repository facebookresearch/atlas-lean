# Sensitive dependence for a map of a metric space

Let $f:X\to X$ be continuous on a metric space with distance $d$. The map has *sensitive dependence on initial conditions* if there is a separation distance $\delta>0$ with the following property: for every $x\in X$ and every radius $\varepsilon>0$, one can choose $y\in X$ and a positive integer $n$ such that

$$
d(x,y)<\varepsilon\qquad\text{and}\qquad d(f^n(x),f^n(y))>\delta.
$$

Here $f^n$ means $n$ iterations of $f$.

## Expansion

Statement prerequisites:

- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)
- [Forward orbit](../preperiodic-points-and-grand-orbits/forward-orbit.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=306), AMS Graduate Studies in Mathematics 140, author's preliminary version, §11.3, pp. 295–296, definition immediately before (11.9).
