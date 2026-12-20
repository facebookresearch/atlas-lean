# Positive rescaling keeps the lifted Prüfer angles in the same quarter-turn

Let $\theta$ and $\widetilde\theta$ be the ordinary and modified Prüfer phases for the same nonzero real solution and a positive scale function $h$. Choose continuous lifts in the same quarter-turn at one point (at an axis use the same lift of that axis). Then at every $x\in[a,b]$,

$$\left\lfloor 2\theta(x)/\pi\right\rfloor=\left\lfloor 2\widetilde\theta(x)/\pi\right\rfloor.$$

In particular the difference of these compatible real phases is bounded by $\pi/2$, regardless of the magnitude of $h$. This is not a claim for two independently chosen lifts differing by full turns. Here $\lfloor t\rfloor$ is the greatest integer at most $t$.

## Depends on

- [Prüfer coordinates of a nonzero solution](../../../../numerical-analysis/discretization-of-differential-equations/numerical-boundary-value-problems/phase-shooting-and-interior-zeros/prufer-radius-and-continuous-phase.md)
- [Regular Sturm–Liouville equation](../../sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/regular-equation.md)
- [Modified Prüfer coordinates for a positive scale function](modified-prufer-coordinates.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [The Euclidean plane](../../../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/plane.md)

## Proof depends on

- [Fundamental matrix of a linear system](../../../linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md): uniqueness for the state $(u,pu')$ rules out a zero state at even one point of a nontrivial solution. Positive scaling preserves both coordinate signs and fixes the axis rays.
- [Intermediate value theorem](../../../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): the dot product of the ordinary and scaled states is $\sqrt h\,u^2+(pu')^2/\sqrt h>0$. Thus their continuous angle difference has positive cosine and cannot leave the interval $(-\pi/2,\pi/2)$ selected initially. Together with the coordinate signs this fixes the same lifted quadrant label, even at an axis.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=183), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §5.5, p. 172, observation after (5.104) and formula (5.105).
