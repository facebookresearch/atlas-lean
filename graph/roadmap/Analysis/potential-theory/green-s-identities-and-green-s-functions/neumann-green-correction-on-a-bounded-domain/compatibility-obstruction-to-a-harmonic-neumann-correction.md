# Compatibility obstruction to a harmonic Neumann correction

Let $\Omega\subset\mathbb R^n$ be a bounded connected domain with smooth boundary $\Sigma$, and write $\nu$ for the **inward** unit normal. For $y\in\Omega$ let $G^0(x,y)$ be the free-space fundamental solution with $\Delta_xG^0=\delta_y$ (the negative of the kernel for $-\Delta$). No harmonic correction $g(\cdot,y)$ smooth up to $\Sigma$ can cancel the flux of this pole on the whole boundary. Instead choose a constant $c$ so that the Neumann problem

$$\Delta_xg(x,y)=c\quad(x\in\Omega),\qquad \partial_{\nu_x}g(x,y)=-\partial_{\nu_x}G^0(x,y)\quad(x\in\Sigma)$$

is compatible. Its compatibility equation is $c|\Omega|-\int_\Sigma\partial_{\nu_x}G^0(x,y)\,dS_x=0$. With that choice a correction $g(\cdot,y)\in C^2(\Omega)\cap C^1(\overline\Omega)$ exists and is unique up to addition of a constant and $G=G^0+g$ has zero inward normal derivative on $\Sigma$. The derivative is in the integration variable $x$, not the pole $y$.

## Depends on

- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md)
- [Continuous derivatives up to the boundary](../differentiability-up-to-the-boundary.md)
- [Free-space fundamental solution of the negative Laplacian](../free-space-fundamental-solution.md): negate the linked kernel of $-\Delta$ to obtain $\Delta_xG^0=\delta_y$.
- [Normal Derivative](../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md): reverse the outward normal used in the linked definition.
- [Surface measure on the boundary](../../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)

## Proof depends on

- [Green's representation formula with the free-space kernel](../representation-by-the-free-space-kernel.md): apply the free-space formula to $u=1$: the integral of the inward derivative of $G^0$ on $\Sigma$ is $-1$. In particular the proposed harmonic correction would have nonzero total flux.
- [Green's second identity](../second-green-identity.md): apply the identity to $1$ and the smooth correction, reversing the normal. This gives the displayed compatibility equation. The free-kernel flux is independent of $y$, so the correcting constant is as well.

## Expansion

Attach classical Neumann existence for compatible smooth volume and boundary data (Ivrii, Theorem 7.1.2(i), p. 250). The flux calculation tests compatibility; it does not prove classical solvability.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=273), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §7.3.3, obstruction and constant-source correction (7.3.22)–(7.3.24), p. 263; free kernel and its sign (7.2.8), p. 260; pure Neumann solvability, Theorem 7.1.2, p. 250. See also Theorem 7.1.2(i), p. 250, for solvability and the additive constant.
