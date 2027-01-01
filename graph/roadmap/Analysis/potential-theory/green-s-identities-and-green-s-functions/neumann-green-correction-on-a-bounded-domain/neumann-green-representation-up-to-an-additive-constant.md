# Neumann Green representation up to an additive constant

Let $\Omega\subset\mathbb R^n$ be a bounded connected domain with smooth boundary $\Sigma$, and write $\nu$ for the **inward** unit normal. For $y\in\Omega$ let $G^0(x,y)$ be the free-space fundamental solution with $\Delta_xG^0=\delta_y$ (the negative of the kernel for $-\Delta$). Let $c=-1/|\Omega|$ and let $g(\cdot,y)\in C^2(\Omega)\cap C^1(\overline\Omega)$ be any solution of $\Delta_xg(x,y)=c$ in $\Omega$ with $\partial_{\nu_x}g(x,y)=-\partial_{\nu_x}G^0(x,y)$ on $\Sigma$ (the compatible constant-source correction), and set $G=G^0+g$. Suppose a real $u\in C^2(\overline\Omega)$ satisfies $\Delta u=f$ and $\partial_\nu u=\psi$, with $\int_\Omega f\,dx+\int_\Sigma\psi\,dS=0$. There is a real constant $C$, independent of $y$, such that

$$u(y)=\int_\Omega G(x,y)f(x)\,dx+\int_\Sigma G(x,y)\psi(x)\,dS_x+C\qquad(y\in\Omega).$$

The boundary term uses the prescribed inward derivative with a plus sign. This representation fixes the solution only up to a constant.

## Depends on

- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Compatibility obstruction to a harmonic Neumann correction](compatibility-obstruction-to-a-harmonic-neumann-correction.md): the constant-source correction defining the Neumann kernel.
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md)
- [Continuous derivatives up to the boundary](../differentiability-up-to-the-boundary.md)
- [Free-space fundamental solution of the negative Laplacian](../free-space-fundamental-solution.md): negate the linked kernel of $-\Delta$ to obtain $\Delta_xG^0=\delta_y$.
- [Normal Derivative](../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md): reverse the outward normal used in the linked definition.
- [Surface measure on the boundary](../../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Green's representation formula with the free-space kernel](../representation-by-the-free-space-kernel.md): start with the free-space representation and reverse both its normal and its kernel conventions.
- [Green's second identity](../second-green-identity.md): apply this identity to $u$ and the smooth correction, not to the singular total kernel across its pole. Combine with the free-space representation. The term from the constant source of $g$ is independent of $y$, and the boundary term containing $u\,\partial_{\nu_x}G$ vanishes.
- [Uniqueness up to a constant for the Neumann problem for Poisson's equation](../neumann-uniqueness-up-to-a-constant.md): two solutions with identical Laplacian and identical inward flux differ by a single constant on the connected domain; reversing the signs of both prescribed data gives the conventions of the linked uniqueness result.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=273), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §7.3.3, (7.3.22)–(7.3.25) and concluding statement, p. 263; inward-normal Green formula (7.2.7), pp. 253 and 260, and the correction method (7.3.7)–(7.3.8), p. 261.
