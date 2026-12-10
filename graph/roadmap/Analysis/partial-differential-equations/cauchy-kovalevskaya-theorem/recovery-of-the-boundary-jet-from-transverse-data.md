# Recovery of the boundary jet from transverse Cauchy data

Fix $k\ge 1$, a smooth hypersurface $\Sigma\subset\mathbb R^n$, a smooth transverse field $\nu$ along it and smooth data $g_0,\ldots,g_{k-1}:\Sigma\to\mathbb R^m$. Suppose $u$ is smooth on a neighborhood of $\Sigma$ and has these transverse Cauchy data. For every $x\in\Sigma$, the data and their tangential derivatives determine the entire jet

$$
J^{k-1}u(x)=\big(u(x),Du(x),\ldots,D^{k-1}u(x)\big).
$$

Thus the recovered differentials give all components through order $k-1$, not just their evaluations in the direction $\nu(x)$.

## Depends on

- [Transverse Cauchy data on a hypersurface](transverse-cauchy-data-on-a-hypersurface.md)
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Partial derivative along a coordinate axis](../../real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Regular level sets are locally graphs](../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/regular-level-sets/regular-level-set-local-graph.md)
- [Chain rule for Jacobian matrices](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)

## Expansion

Attach the triangular recovery of the successive transverse derivative components in adapted coordinates used in Driver’s proof of Proposition 39.4, pp. 838–839.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego lecture notes, June 9, 2003, §39.1, equation (39.11) and the definition of the jet immediately below it, equation (39.12) and Proposition 39.4, printed p. 838; proof through p. 839.
