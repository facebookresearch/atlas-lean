# Paparella–Young horizontal convection theorem

A Boussinesq fluid whose buoyancy is forced only at its upper surface has mean kinetic-energy dissipation bounded by the diffusivity times the imposed buoyancy contrast over the depth, so the flow cannot remain turbulent as the diffusivity tends to zero.

## Statement

Let $\mathcal D=\{(x,y,z):(x,y)\in\Sigma,\ -H<z<0\}$ with $\Sigma\subset\mathbb{R}^2$ bounded (or periodic), and consider the Boussinesq equations with kinematic viscosity $\nu>0$ and buoyancy diffusivity $\kappa>0$:

$$
\begin{aligned}
\partial_t\mathbf u+\mathbf u\cdot\nabla\mathbf u+\nabla p&=b\,\hat{\mathbf z}+\nu\nabla^2\mathbf u,\qquad \nabla\cdot\mathbf u=0,\\
\partial_tb+\mathbf u\cdot\nabla b&=\kappa\nabla^2b ,
\end{aligned}
$$

where $b$ is buoyancy (gravity included). The velocity has no normal flow on $\partial\mathcal D$ with no-slip walls (or stress-free flat walls); the sides and bottom are insulating, $\partial_nb=0$; and the top satisfies $b(x,y,0,t)=b_s(x,y)$ with $b_s$ continuous, $\Delta b=\max b_s-\min b_s$. For a sufficiently regular solution whose long-time averages $\langle\cdot\rangle$ (over $\mathcal D$ and $t\to\infty$) exist, the mean dissipation rate $\varepsilon=\nu\langle|\nabla\mathbf u|^2\rangle$ satisfies

$$
\varepsilon=\langle wb\rangle\le\frac{\kappa\,\Delta b}{H}.
$$

Consequently, with $\nu$ and the forcing fixed, $\varepsilon\to 0$ as $\kappa\to 0$, and if the Prandtl number $\nu/\kappa$ is held fixed then $\langle|\nabla\mathbf u|^2\rangle$ stays bounded as $\nu,\kappa\to 0$: horizontal convection is not turbulent in the limit of vanishing diffusivities in the sense of Kolmogorov's finite-dissipation law. This gives a precise form of Sandström's principle that surface buoyancy forcing alone cannot drive a vigorous overturning.

## Depends on

- [Brunt–Väisälä frequency of a stratified ocean](../buoyancy-frequency-of-a-stratified-ocean/brunt-vaisala-sq-sign-ocean.md)

## Proof depends on

None.

## Sources

- F. Paparella and W. R. Young, Horizontal convection is non-turbulent, Journal of Fluid Mechanics 466 (2002).
- J. W. Sandström, Dynamische Versuche mit Meerwasser, Annalen der Hydrographie und Maritimen Meteorologie 36 (1908).
- G. O. Hughes and R. W. Griffiths, Horizontal convection, Annual Review of Fluid Mechanics 40 (2008).
