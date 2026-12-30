# Diffusive heat and solute balances in a mushy layer

A **mushy layer** contains growing crystals and liquid in the gaps between them. In the binary alloy model with solute-free crystals, average over volumes that contain many crystal branches but span only a small part of the layer. Treat temperature $T$ and liquid solute concentration $C$ (percent by mass) as uniform across a typical gap. Neglect gravity and surface energy. Use the extended Boussinesq approximation: keep each phase's density in the heat balance but neglect any flow that a density difference would induce during freezing. Transport is purely diffusive. Use the planar model's primary liquidus branch $T_L(C)=-\Gamma C$ for $0\le C\le C_E$, where $\Gamma>0$ and $C_E$ is the eutectic concentration. Impose local equilibrium only where the interstitial liquid lies on this branch.

Let $\phi$ be the solid volume fraction and $\chi=1-\phi$ the liquid fraction. For phase $i=s$ (solid) or $i=\ell$ (liquid), take constant density $\rho_i>0$, specific heat $c_i>0$ and thermal conductivity $k_i>0$. Write $L>0$ for latent heat per unit mass and $D>0$ for solute diffusivity in the liquid, both constant. Use the mixture conductivity $k_m$ and volumetric heat capacity $b_m$ given by

$$
k_m=\chi k_\ell+\phi k_s,\qquad
b_m=\chi\rho_\ell c_\ell+\phi\rho_s c_s.
$$

On any open region of space and time inside the layer where $0<\phi<1$, $0\le C\le C_E$ and the derivatives below exist classically, the **diffusive mushy-layer model** imposes the local balances and liquidus constraint

$$
\begin{aligned}
b_m\,\partial_t T &= \nabla\cdot(k_m\nabla T)+\rho_s L\,\partial_t\phi,\\
\chi\,\partial_t C &= \nabla\cdot(D\chi\nabla C)+C\,\partial_t\phi,\\
T &= T_L(C).
\end{aligned}
$$

Here $t$ is time and $\nabla$ differentiates in space. As crystals grow, the term $\rho_s L\,\partial_t\phi$ supplies latent heat, while $C\,\partial_t\phi$ accounts for solute rejected into the remaining liquid. These are interior equations, not jump conditions at the edges of the layer.

## Depends on

- [Solute rejection at a planar freezing front](solute-rejection-at-a-planar-freezing-front.md)

## Proof depends on

None.

## Sources

- M. G. Worster, [*Solidification of an alloy from a cooled boundary*](https://www.damtp.cam.ac.uk/user/mgw1/5.pdf), Journal of Fluid Mechanics **167** (1986), §2, pp. 483–485, figure 1(b) and (2.1); §3, pp. 485–486 for phase properties and the extended Boussinesq approximation (p. 486, after (3.1c)); §4, p. 488 for the layer; §5, pp. 489–490, (5.1)–(5.5) and the paragraph coupling the balances to (2.1). Here $b_m$ stands for $(\rho C_p)_m$ and $\ell$ labels the liquid.
