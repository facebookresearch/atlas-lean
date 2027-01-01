# Wave-energy balance below a horizontal cut

**Lemma (Ivrii, §9.2.1, (9.2.2)–(9.2.3), and the horizontal truncation in the proof of Theorem 9.2.2, p. 291).** Fix $c>0$. Let $u$ be a real $C^2$ function on a neighborhood of the closure of a bounded spacetime domain $\Omega\subset\mathbb R_t\times\mathbb R_x^n$, satisfying $u_{tt}-c^2\Delta_x u=0$ in $\Omega$. Define its energy density $e$ and spacetime energy current $J$ by

$$
e=\tfrac12\bigl(u_t^2+c^2|\nabla_x u|^2\bigr),\qquad J=(e,-c^2u_t\nabla_x u).
$$

For a time $T$, put $\Omega_T=\Omega\cap\{t<T\}$ and $D_T=\{x:(T,x)\in\Omega\}$. Consider a cut for which the divergence theorem applies on $\Omega_T$, with boundary given, up to surface measure zero, by the inherited portion $\partial\Omega\cap\{t<T\}$ and the cap $\{T\}\times D_T$. Then

$$
\int_{D_T}e(T,x)\,dx=-\int_{\partial\Omega\cap\{t<T\}}J\cdot\nu\,d\sigma,
$$

where $\nu$ is the inherited outward unit normal and $d\sigma$ is spacetime surface measure.

Multiplying the wave equation by $u_t$ gives $\partial_t e-c^2\nabla_x\cdot(u_t\nabla_x u)=0$, the local conservation law (9.2.2). Thus the total outward flux on the cut domain is zero. The cap has outward unit normal $(1,0)$, so its flux density is $e$, and its surface measure is $dx$.

## Depends on

- [Classical time derivative](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Laplace–Beltrami operator](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md): here the Laplacian is Euclidean and acts only on the spatial variables.

## Proof depends on

- [Product rule for partial derivatives](../../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md)
- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)
- [Unification of Green's, Stokes', divergence, and Cauchy integral theorems](../../../../../LinearAlgebra/bilinear-and-quadratic-forms/clifford-algebras-and-spin-geometry/geometric-algebra-and-calculus/unification-of-green-stokes-divergence-and-cauchy-theorems.md): apply the divergence theorem to the spacetime current on the cut domain.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=301), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §9.2.1, (9.2.1)–(9.2.3), p. 289, and §9.2.3, horizontal truncation and cap normal in the proof of Theorem 9.2.2, p. 291.
