# Conservation of total energy for a classical Dirichlet wave

Let $\Omega\subset\mathbb R^n$ be a bounded open set with smooth boundary, and let $0<T<\infty$. Suppose $u$ is real-valued and in $C^2(\overline\Omega\times[0,T])$, with $u_{tt}=\Delta_x u$ on $\Omega\times(0,T)$. Assume that $u=0$ on the lateral boundary $\partial\Omega\times[0,T]$. Its total energy is

$$
 E(t)=\frac12\int_\Omega\left(u_t(x,t)^2+|\nabla_x u(x,t)|^2\right)\,dx.
$$

Then $E'(t)=0$ for $0<t<T$, and $E(t)=E(0)$ for $0\le t\le T$. The initial displacement and velocity need not vanish throughout the interior.

## Depends on

- [Energy density and flux of a classical scalar wave](energy-density-and-flux-of-a-classical-wave.md)
- [Real $n$-space with the Euclidean norm](../../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Domain with `Cᵏ` boundary](../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-boundary-of-class.md): the spatial boundary is smooth.
- [Boundary of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Closure of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Classical time derivative](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Gradient of a function on Euclidean coordinate space](../../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md)
- [Laplace–Beltrami operator](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md): take the Euclidean spatial Laplacian $\Delta_x=\sum_j\partial_{x_j}^2$.
- [Euclidean Volume](../../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): continuity and boundedness on the closed cylinder give continuity of the total energy at the endpoint times.
- [Local conservation of energy for the classical wave equation](local-conservation-of-classical-wave-energy.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../../Topology/metric-spaces/heine-borel.md): the closure of the bounded spatial domain times a compact time interval is compact.
- [Extreme value theorem](../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): the continuous time derivative of the energy density is uniformly bounded on that compact set.
- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): the bound is integrable over the bounded domain, so the energy can be differentiated under the integral sign.
- [Unification of Green's, Stokes', divergence, and Cauchy integral theorems](../../../../../LinearAlgebra/bilinear-and-quadratic-forms/clifford-algebras-and-spin-geometry/geometric-algebra-and-calculus/unification-of-green-stokes-divergence-and-cauchy-theorems.md): for fixed $t$, apply Gauss to the $C^1$ spatial field $u_t\nabla_x u$. Its divergence is $\nabla_xu_t\cdot\nabla_xu+u_t\Delta_xu$. Its boundary term $u_t\partial_\nu u$ vanishes because differentiating the identically zero lateral trace in time gives $u_t=0$ there.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): in one space dimension the integrated divergence is the endpoint flux difference on each interval component.
- [Mean value theorem for real functions](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=299), Toronto PDF build of 28 January 2026, §9.2.1, (9.2.2)–(9.2.3), p. 289: the integrated flux identity on a spacetime domain, here a fixed cylinder at unit speed.
- Juha Kinnunen, [*Partial Differential Equations*, §6.7](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=192), Aalto University, 2025, definition of the cylinder, its boundary and the energy on printed p. 189; energy calculation on p. 190 before Theorem 6.26. That calculation is presented with zero data also on the initial face; the cylinder flux identity cited above permits nonzero initial displacement.
- [Kinnunen, §4.1, Theorems 4.4 and 4.5(1)](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=102), printed p. 99: the first Green identity used on p. 190 follows here by applying (4.4) to $u_t$ and $\partial_{x_j}u$ and summing over $j$.

## Related topics

- [Conserved energy of the wave mode cos(ct) cos x](../../../../ordinary-differential-equations/mechanical-and-engineering-models/a-smooth-wave-mode-and-its-conserved-energy/wave-mode-energy-conserved.md): conservation for a specific cosine mode with zero normal derivative, not the Dirichlet boundary condition.
