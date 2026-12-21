# A classical energy estimate for forced Dirichlet heat flow

Let $T>0$ and let $\Omega\subset\mathbb R^n$ be bounded and open, with $C^1$ boundary for classical integration by parts. Let $u$ be a smooth real solution up to the boundary of

$$
 u_t=\Delta_xu+f\quad\text{in }\Omega\times(0,T),\qquad
 u=0\quad\text{on }\partial\Omega\times(0,T],\qquad u(\cdot,0)=g.
$$

There is a finite constant $C(T)$, depending only on $T$, such that

$$
\max_{0\le t\le T}\left(\int_\Omega u(x,t)^2\,dx\right)^{1/2}
+\left(\int_0^T\!\int_\Omega \bigl(u(x,t)^2+|\nabla_xu(x,t)|^2\bigr)\,dx\,dt\right)^{1/2}
\le C(T)\left[
 \left(\int_0^T\!\int_\Omega f(x,t)^2\,dx\,dt\right)^{1/2}
 +\left(\int_\Omega g(x)^2\,dx\right)^{1/2}\right].
$$

## Depends on

- [Space-time cylinder](../cylinder.md)
- [Domain with `Cᵏ` boundary](../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-boundary-of-class.md): use boundary regularity of order one.
- [Boundary of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Classical time derivative](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Laplace–Beltrami operator](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md): the spatial coordinate Laplacian.
- [Euclidean Volume](../../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Gradient of a function on Euclidean coordinate space](../../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Least upper bound of a subset](../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)

## Proof depends on

- [Energy balance for the forced Dirichlet heat equation](energy-balance-for-the-forced-dirichlet-heat-equation.md)
- [Estimate of the forcing work in the Dirichlet heat energy balance](forcing-work-bound-for-the-dirichlet-heat-equation.md)
- [Monotonicity of the integral of integrable functions](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)
- [Integral of a constant](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md)

## Sources

- John K. Hunter, [*Notes on Partial Differential Equations*](https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf#page=184), UC Davis, revised June 18, 2014, §6.1, problem (6.2), p. 177, and estimate (6.4), p. 178; §4.4, (4.13), p. 99, for the standard first-order norm written here in terms of the classical gradient. (not read; unverified)
