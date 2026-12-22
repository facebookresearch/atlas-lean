# Lorenz ellipsoid from the region of nondecrease

Take the shifted quadratic $L$ of the Lorenz system and put

$$
E=\{(x,y,z):rx^2+y^2+b(z-r)^2\le br^2\},\qquad M=\max_{u\in E}L(u).
$$

The outer ellipsoid used for the trapping estimate is the *open* sublevel set

$$
E_1=\{u\in\mathbb R^3:L(u)<M+1\}.
$$

## Depends on

- [Lorenz system with positive parameters](lorenz-system-with-positive-parameters.md)
- [Shifted quadratic function for the Lorenz system](shifted-quadratic-function.md)
- [Ellipsoid with centre $a$ and matrix $A$](../../../../../convex-analysis-and-variations/optimization-algorithms/ellipsoid-method/ellipsoid.md): the closed set $E$ in the maximum; $E_1$ is given by a strict inequality.

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../../../Topology/metric-spaces/heine-borel.md): $E$ is a nonempty compact ellipsoid in $\mathbb R^3$.
- [Extreme value theorem](../../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): the continuous function $L$ attains its maximum on $E$.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=247), AMS Graduate Studies in Mathematics 140, §8.2, p. 236, definitions of $E$, $M$ and $E_1$ immediately after (8.26).
