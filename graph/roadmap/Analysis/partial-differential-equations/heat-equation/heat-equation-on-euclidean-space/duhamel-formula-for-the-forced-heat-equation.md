# Duhamel formula for the forced heat equation on Euclidean space

Let $g:\mathbb R^d\to\mathbb C$ be bounded and continuous. Let $F\in C_b^{1,2}([0,\infty)\times\mathbb R^d)$: $F$, its first time derivative, and its first and second spatial derivatives are bounded and continuous. For $s>0$ set $p_s(z)=(2\pi s)^{-d/2}\exp(-|z|^2/(2s))$, and let $*$ denote convolution in the spatial variables. Define, for $t>0$,

$$
u(t,x)=(p_t*g)(x)+\int_0^t\bigl(p_{t-s}*F(s,\cdot)\bigr)(x)\,ds.
$$

Then $\partial_t u(t,x)=\tfrac12\Delta_x u(t,x)+F(t,x)$ for $t>0$ and $x\in\mathbb R^d$, and $\lim_{t\downarrow0}u(t,x)=g(x)$ at every $x$.

## Depends on

- [Fundamental solution of the heat equation](../heat-kernel.md)
- [Heat convolution](../heat-convolution.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Extended supremum norm on a set](../../../sequences-and-series/convergence/normal-convergence-of-series-of-functions/sup-norm-on.md)
- [The class $C^{2,1}(\overline{\Omega}\times(0,\infty))$](../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/is-c21.md)
- [Partial derivative](../../../function-spaces/sobolev-embedding-theorem/partial-deriv.md)
- [Classical time derivative](../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)

## Proof depends on

- [The heat convolution solves the heat equation](../heat-convolution-satisfies-heat-equation.md)
- [Initial trace of heat convolution for data of Gaussian growth](initial-trace-for-gaussian-growth-data.md)
- [The heat kernel solves the heat equation](../heat-kernel-has-deriv-at-time-eq-laplaci.md)
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Derivative of an interval integral at the upper endpoint](../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)

## Expansion

Attach the spatial integration by parts and the approximate-identity limit with a varying time slice of the forcing used in Driver’s proof of Theorem 45.3 (Chapter 45, p. 951).

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, part 2](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego lecture notes, June 9, 2003, Chapter 45, Theorem 45.1 and (45.3)–(45.4), pp. 949–950; Theorem 45.3, p. 951.

## Related topics

- [Heat Duhamel solves heat](../../heat-kernel-duhamel-derivatives/heat-duhamel-solves-heat.md)
