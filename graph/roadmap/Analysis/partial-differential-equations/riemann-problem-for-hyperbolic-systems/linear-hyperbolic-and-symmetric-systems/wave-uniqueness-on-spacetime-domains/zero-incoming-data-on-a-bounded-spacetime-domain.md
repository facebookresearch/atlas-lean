# Zero incoming data on a bounded spacetime domain

Fix a wave speed $c>0$. Let $\Omega\subset\mathbb R_t\times\mathbb R_x^n$ be a bounded connected domain with piecewise smooth boundary consisting of incoming faces $\Sigma_-$ and outgoing faces $\Sigma_+$, with the respective normal inequalities at their regular points. Let $u$ be a real classical solution, twice continuously differentiable up to the faces, of

$$u_{tt}-c^2\Delta_xu=0\quad\text{in }\Omega.$$

Assume that the domain is Lipschitz and that the field extends to a twice continuously differentiable function on an open neighborhood of its closure.

If $u=0$ and $u_t=0$ on $\Sigma_-$, then $u=0$ throughout $\Omega$. No Cauchy data are prescribed on $\Sigma_+$.

## Depends on

- [Spacetime boundary types for a wave speed](spacetime-boundary-types-for-a-wave-speed.md)
- [Connected space](../../../../../Topology/general-topology/connectedness/connected-space.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Classical time derivative](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Laplace–Beltrami operator](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md): the Euclidean spatial Laplacian is the sum of the spatial second partial derivatives.

## Proof depends on

- [Sign of the normalized wave flux form](sign-of-the-normalized-wave-flux-form.md)
- [Product rule for partial derivatives](../../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md): multiply the wave equation by $u_t$ as in (9.2.2).
- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)
- [Unification of Green's, Stokes', divergence, and Cauchy integral theorems](../../../../../LinearAlgebra/bilinear-and-quadratic-forms/clifford-algebras-and-spin-geometry/geometric-algebra-and-calculus/unification-of-green-stokes-divergence-and-cauchy-theorems.md): use the scalar divergence theorem in spacetime on the portion below a horizontal slice.
- [Implicit function theorem](../../../../real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md): the incoming normal has nonzero time component, so each smooth incoming face is locally a time graph; zero trace and $u_t=0$ there give zero spatial gradient.
- [A nonnegative function with integral zero vanishes almost everywhere](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md): the integrand on the horizontal cap is continuous and nonnegative, so zero cap energy forces it to vanish everywhere on the open slice.
- [Is const of mfderiv eq zero](../../../../../Geometry/differential-geometry/differentiable-manifolds/derivatives/derivatives-and-tangent-maps-on-manifolds/derivative-of-a-map-between-manifolds/is-const-of-mfderiv-eq-zero-2.md): after all first derivatives vanish in the connected interior, the zero trace fixes the constant.
- [Zero wave-energy flux on an incoming face](zero-wave-energy-flux-on-an-incoming-face.md)
- [Wave-energy balance below a horizontal cut](wave-energy-balance-below-a-horizontal-cut.md)

## Expansion


The zero incoming flux and horizontal-cut balance give zero cap energy at admissible cuts, since the inherited outgoing flux is nonnegative even on characteristic faces. It remains to justify that there are enough admissible cuts for the stated Lipschitz, piecewise smooth domain to conclude that the first derivatives vanish throughout the interior.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=301), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §§9.2.1–9.2.3, (9.2.1)–(9.2.5) and Theorem 9.2.2, pp. 289–292; horizontal truncation in the proof, p. 291.
