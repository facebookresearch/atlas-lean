# Initial trace of heat convolution for data of Gaussian growth

Suppose $f:\mathbb R^n\to\mathbb R$ is continuous and $|f(y)|\le M\exp(c|y|^2/2)$ for all $y$, with $M$ finite and $c>0$. Put $p_t(z)=(2\pi t)^{-n/2}\exp(-|z|^2/(2t))$ and $u(t,x)=(p_t*f)(x)$, using convolution in space, for $0<t<1/c$. For every nonempty compact $K\subset\mathbb R^n$,

$$
\lim_{t\downarrow0}\sup_{x\in K}|u(t,x)-f(x)|=0.
$$

Thus $u$, with initial values $u(0,x)=f(x)$, solves $\partial_t u=\tfrac12\Delta_x u$ on $(0,1/c)\times\mathbb R^n$.

## Depends on

- [Gaussian bounds on spatial growth](gaussian-bounds-on-spatial-growth.md)
- [Fundamental solution of the heat equation](../heat-kernel.md)
- [Heat convolution](../heat-convolution.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Compact space](../../../../Topology/topological-spaces/compact-space.md)
- [Extended supremum norm on a set](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/sup-norm-on.md)
- [Classical time derivative](../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)

## Proof depends on

- [Short-time heat convolution for data of Gaussian growth](short-time-heat-convolution-for-gaussian-growth-data.md)
- [The heat kernel has total mass one](../integral-heat-kernel.md)
- [The heat kernel is positive](../heat-kernel-pos.md)

## Expansion

- Prove that a continuous function on $\mathbb R^n$ is uniformly continuous on every closed ball (used without proof in Driver, 2003, §45.1, proof of Proposition 45.6, p. 953).
- Prove that there is a polynomial $q_n$ with $\int_{|y|\ge\delta}e^{-\beta|y|^2}\,dy\le\delta^n q_n\bigl(1/(\beta\delta^2)\bigr)e^{-\beta\delta^2}$ for all $\beta,\delta>0$ (Driver, 2003, §45.1, Lemma 45.5, pp. 952–953).

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, part 2](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego lecture notes, June 9, 2003, Chapter 45, (45.3), p. 949; §45.1, Propositions 45.4 (p. 952) and 45.6 (statement p. 953, proof pp. 953–954), with Lemma 45.5, pp. 952–953.

## Related topics

- [Initial trace of the time-scaled heat solution for exponentially growing data](../heat-evolution-for-exponentially-growing-data/heat-solution-tendsto-zero-scaled-of-exp.md)
