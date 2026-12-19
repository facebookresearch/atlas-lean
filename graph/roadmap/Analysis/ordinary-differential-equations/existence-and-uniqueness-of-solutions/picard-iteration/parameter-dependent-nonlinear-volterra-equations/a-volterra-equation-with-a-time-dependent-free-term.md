# A nonlinear Volterra equation with a time-dependent free term

Fix $T>0$, $I=[-T,T]$, a closed set $V\subseteq\mathbb R^n$ and a nonempty compact parameter set $\Lambda\subseteq\mathbb R^n$. Let $k:I\times\Lambda\to V$ and $K:I\times V\times\Lambda\to\mathbb R^n$ be continuous. For fixed $\lambda\in\Lambda$ the nonlinear Volterra equation here asks for a continuous curve $x(\cdot,\lambda)$ with values in $V$ on an interval containing zero, satisfying

$$x(t,\lambda)=k(t,\lambda)+\int_0^t K(s,x(s,\lambda),\lambda)\,ds.$$

The integral is oriented when $t<0$. The given term $k$ is a function of time, not just the initial value; the integral equation does not require a time derivative of $k$.

## Depends on

- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Closed set](../../../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=282), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §9.4, (9.49)–(9.50), p. 271.
