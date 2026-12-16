# Energy balance for the forced Dirichlet heat equation

Let $T>0$ and let $\Omega\subset\mathbb R^n$ be bounded and open, with $C^1$ boundary for classical integration by parts. Let $u$ be a smooth real solution up to the boundary of

$$
 u_t=\Delta_xu+f\quad\text{in }\Omega\times(0,T),\qquad
 u=0\quad\text{on }\partial\Omega\times(0,T],\qquad u(\cdot,0)=g.
$$

Write $E(t)=\tfrac12\int_\Omega u(x,t)^2\,dx$, $D(t)=\int_\Omega |\nabla_xu(x,t)|^2\,dx$ and $W(t)=\int_\Omega f(x,t)u(x,t)\,dx$. The instantaneous and cumulative balances are

$$
 E'(t)+D(t)=W(t)\quad(0<t<T),\qquad
 E(t)+\int_0^tD(s)\,ds=\frac12\int_\Omega g^2\,dx+\int_0^tW(s)\,ds\quad(0\le t\le T).
$$

## Depends on

- [Space-time cylinder](../cylinder.md)
- [Domain with `Cᵏ` boundary](../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-boundary-of-class.md): use boundary regularity of order one.
- [Boundary of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Classical time derivative](../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Laplace–Beltrami operator](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md): the spatial coordinate Laplacian.
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Gradient of a function on Euclidean coordinate space](../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md)

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Expansion

Attach the spatial integration-by-parts identity with zero boundary term for $u\Delta_xu$, as used in Hunter §6.1, p. 178 (Theorem 2.23, (2.10), p. 32). (not read; unverified)

## Sources

- John K. Hunter, [*Notes on Partial Differential Equations*](https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf#page=184), UC Davis, revised June 18, 2014, §6.1, (6.1)–(6.2), p. 177, and the differential balance and its time integral (6.3), p. 178; §2.5, Theorem 2.23, (2.10), p. 32, for the classical boundary assumptions. (not read; unverified)

## Related topics

- [Energy identity for the heat equation with Robin boundary conditions](../../../../Physics/thermodynamics-and-heat-transfer/heat-conduction-and-extended-surfaces/conduction-ports/robin-energy-has-deriv-at.md): a one-dimensional boundary exchange identity with Robin rather than zero Dirichlet data.
