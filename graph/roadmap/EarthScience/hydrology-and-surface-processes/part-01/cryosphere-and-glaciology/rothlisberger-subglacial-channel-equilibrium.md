# Röthlisberger Subglacial Channel Equilibrium

A subglacial channel whose walls are melted by viscous dissipation of the flowing water and closed by creep of the overlying ice has a unique equilibrium size, and its effective pressure increases with discharge.

Let a channel of cross-sectional area $S>0$ carry water discharge $Q>0$ under hydraulic potential gradient $\Psi>0$. Let $\rho_i$ be the ice density, $L$ the latent heat of fusion, $A>0$ the Glen rate factor, $n\geq1$ the flow exponent and $N$ the effective pressure, which is ice overburden minus water pressure. Assume all dissipated energy melts the channel walls and that the walls close by creep at the rate of a cylindrical cavity in Glen-law ice. The area then evolves by

$$\frac{dS}{dt}=\frac{Q\Psi}{\rho_iL}-2A\left(\frac{N}{n}\right)^nS.$$

Turbulent flow obeys a resistance law with constants $k>0$ and $\alpha>1$; Manning friction gives $\alpha=4/3$ and Darcy–Weisbach friction gives $\alpha=5/4$:

$$Q=kS^{\alpha}\Psi^{1/2}.$$

Then for every $Q>0$ and $\Psi>0$ there is exactly one steady state, given by

$$S_*=\left(\frac{Q}{k\Psi^{1/2}}\right)^{1/\alpha},\qquad N_*=\left(\frac{n^nk^{1/\alpha}}{2A\rho_iL}\right)^{1/n}Q^{\frac{\alpha-1}{n\alpha}}\Psi^{\frac{2\alpha+1}{2n\alpha}}.$$

In particular $\partial N_*/\partial Q>0$. A larger channel in equilibrium carries water at lower pressure, so neighboring channels drain into the larger one and an equilibrium drainage system is arborescent. For fixed $Q$, $\Psi$ and $N=N_*$, the area relaxes to $S_*$, because the right-hand side of the evolution law is then strictly decreasing in $S$. If instead $\Psi$ and $N$ are fixed and $Q=kS^{\alpha}\Psi^{1/2}$ follows the channel, the right-hand side becomes $\frac{k\Psi^{3/2}}{\rho_iL}S^{\alpha}-2A\left(\frac{N}{n}\right)^nS$, whose derivative at $S_*$ is $(\alpha-1)\,2A\left(\frac{N}{n}\right)^n>0$, so the equilibrium is unstable.

## Depends on

None.

## Proof depends on

None.

## Sources

- H. Röthlisberger, Water pressure in intra- and subglacial channels, Journal of Glaciology 11 (1972), pp. 177-203, [DOI:10.3189/s0022143000022188](https://doi.org/10.3189/s0022143000022188).
- J. F. Nye, The flow law of ice from measurements in glacier tunnels, laboratory experiments and the Jungfraufirn borehole experiment, Proceedings of the Royal Society A 219 (1953).
- K. M. Cuffey and W. S. B. Paterson, The Physics of Glaciers, 4th ed., Academic Press (2010).
