# Poincaré–Cartan form and first-variation formula

The Poincaré–Cartan $m$-form $\Theta_{\mathcal{L}}$ on $J^1 E$ provides a coordinate-invariant formulation of first-order field theory whose exterior derivative separates the Euler–Lagrange bulk term from the boundary flux.

Let $\pi : E \to M$ be a smooth fibered manifold over an oriented $m$-manifold $M$ ($m \ge 1$), and let $\mathcal{L} = L(x, u, u_\mu)\,\mathrm{vol}$ be a smooth first-order Lagrangian density on $J^1 E$. In any oriented adapted chart $(x^\mu, u^a, u^a_\mu)$ with $\mathrm{vol} = dx^1 \wedge \dots \wedge dx^m$, write $\mathrm{vol}_\mu = \iota_{\partial_{x^\mu}} \mathrm{vol}$ for the contracted $(m-1)$-form and $\theta^a = du^a - u^a_\nu\,dx^\nu$ for the contact $1$-forms on $J^1 E$.

The Poincaré–Cartan $m$-form associated to $\mathcal{L}$ is defined by

$$
\Theta_{\mathcal{L}} = L\,\mathrm{vol} + \frac{\partial L}{\partial u^a_\mu}\,\theta^a \wedge \mathrm{vol}_\mu \in \Omega^m(J^1 E).
$$

This form is independent of the choice of adapted coordinates (it is canonically constructed from the vertical endomorphism of $J^1 E$) and satisfies the pullback identity $(j^1 \phi)^* \Theta_{\mathcal{L}} = (j^1 \phi)^* \mathcal{L}$ for every smooth section $\phi$ because $(j^1 \phi)^* \theta^a = 0$.

The associated **multisymplectic $(m+1)$-form** on $J^1 E$ is defined as $\Omega_{\mathcal{L}} = -d\Theta_{\mathcal{L}} \in \Omega^{m+1}(J^1 E)$. For any projectable smooth vector field $X$ on $E$ with first prolongation $Y = \operatorname{pr}^{(1)} X$ on $J^1 E$ and evolutionary vertical part $Q^a = \varphi^a - u^a_\mu \xi^\mu$, Cartan's magic formula $\mathcal{L}_Y \Theta = \iota_Y d\Theta + d(\iota_Y \Theta)$ (with $\Theta = \Theta_{\mathcal{L}}$) splits the Lie derivative of $\Theta_{\mathcal{L}}$ into its interior contraction with $-\Omega_{\mathcal{L}}$ (the bulk variation) and an exact boundary differential $d(\iota_Y \Theta_{\mathcal{L}})$.

## Depends on

- [First jet bundle and prolongation of sections](first-jet-bundle-and-prolongation.md)
- [First variation and Euler–Lagrange equations on jet bundles](lagrangian-density-and-euler-lagrange-field-equations.md)

## Proof depends on

- [First jet bundle and prolongation of sections](first-jet-bundle-and-prolongation.md)
- [First variation and Euler–Lagrange equations on jet bundles](lagrangian-density-and-euler-lagrange-field-equations.md)

## Sources

- D. J. Saunders, *The Geometry of Jet Bundles*, London Mathematical Society Lecture Note Series 142, Cambridge University Press, 1989. https://doi.org/10.1017/CBO9780511526411, Chapter 4, §§4.5–4.6 (the Cartan form on $J^1\pi$ and the Euler–Lagrange equations).
- G. Giachetta, L. Mangiarotti and G. Sardanashvily, *Advanced Classical Field Theory*, World Scientific, 2009. https://doi.org/10.1142/7189, Chapter 1, §1.3 (Poincaré–Cartan form and the first variational formula).
